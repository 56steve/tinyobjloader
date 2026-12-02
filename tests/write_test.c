/*
 * write_test.c -- tests for tobj_write (the canonical .obj writer).
 * Build via tests/Makefile (`check_write`) with ASan+UBSan.
 */
#include "acutest.h"
#include "../tiny_obj_c.h"
#include "../tobj_write.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_MATERIALS 300

static char g_mtl[NUM_MATERIALS * 32];
static char g_obj[NUM_MATERIALS * 32 + 64];

static tobj_result resolve_mtl(void *ud, const char *name,
                               tobj_mtl_source *out) {
  (void)ud;
  (void)name;
  memset(out, 0, sizeof *out);
  out->data = (const uint8_t *)g_mtl;
  out->len = strlen(g_mtl);
  return TOBJ_OK;
}

/* One triangle per material, so material i is used by face i. */
static void test_many_materials(void) {
  size_t mtl_len = 0, obj_len = 0;
  int i;
  obj_len += (size_t)snprintf(g_obj, sizeof g_obj,
                              "mtllib m.mtl\nv 0 0 0\nv 1 0 0\nv 0 1 0\n");
  for (i = 0; i < NUM_MATERIALS; i++) {
    mtl_len += (size_t)snprintf(g_mtl + mtl_len, sizeof g_mtl - mtl_len,
                                "newmtl m%d\n", i);
    obj_len += (size_t)snprintf(g_obj + obj_len, sizeof g_obj - obj_len,
                                "usemtl m%d\nf 1 2 3\n", i);
  }

  tobj_scene_f sc;
  tobj_load_config cfg = tobj_default_config();
  cfg.mtl_resolver = resolve_mtl;
  TEST_CHECK(tobj_load_obj_from_memory_f(&sc, (const uint8_t *)g_obj, obj_len,
                                         &cfg, NULL) == TOBJ_OK);
  TEST_CHECK(sc.num_materials == NUM_MATERIALS);

  size_t need = tobj_write_obj_f(&sc, NULL, 0);
  char *out = (char *)malloc(need + 1);
  if (!TEST_CHECK(out != NULL)) {
    tobj_scene_free_f(&sc);
    return;
  }
  TEST_CHECK(tobj_write_obj_f(&sc, out, need + 1) == need);
  tobj_scene_free_f(&sc);

  /* Every face keeps its material name, including those past index 255. */
  char expect[32];
  for (i = 0; i < NUM_MATERIALS; i++) {
    snprintf(expect, sizeof expect, "usemtl m%d\n", i);
    if (!TEST_CHECK_(strstr(out, expect) != NULL, "missing: %s", expect)) break;
  }
  free(out);
}

TEST_LIST = {
    {"many_materials", test_many_materials},
    {NULL, NULL},
};
