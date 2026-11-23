import Obj.C.Proofs.ObjLineIndexBody
namespace Obj.C.Proofs
open Obj.C Obj

/-- One loop-body iteration ending in `break` (the final line). -/
theorem liBody_break_exs (s : State) (vb ob len start i n ocap : Nat)
    (buf out0 out : Block) (pref : List (Nat × Nat))
    (h : LIInv vb ob len start i n ocap buf out0 out pref s)
    (hstart : start ≤ len) (hocap : 16 * len ≤ ocap)
    (hne : vb ≠ ob) (hilt : i < len) (hlenb : len ≤ buf.length)
    (hb64 : buf.length < 18446744073709551616)
    (hge : nextEolFrom buf i len ≥ len) :
    ∃ s', ExS Gen.prog s liBodyStmt .brk s' ∧
      s'.mem ob = some (writeLineAt out n i (nextEolFrom buf i len - i)) ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (n + 1)) ∧
      s'.ro = false ∧
      (∀ b, b ≠ ob → s'.mem b = s.mem b) := by
  rcases h with ⟨hmb, hmo, hleno, hro, h0, h1, h2, h3, h4, hile, hnle, hn, hpref, hwrite⟩
  have hlt : n < len := by
    have hlenle := lineIndexAux_length_le (b := buf) (i := start) (len := len) hstart
    have htot : (lineIndexAux buf start len).length =
        n + (lineIndexAux buf i len).length := by
      rw [hpref, List.length_append, ← hn]
    have hpos : 0 < (lineIndexAux buf i len).length := lineIndexAux_length_pos buf hilt
    omega
  have hcap : 16 * n + 16 ≤ out.length := by
    rw [hleno]
    have : 16 * n + 16 ≤ 16 * len := by omega
    omega
  obtain ⟨s1, hset5, hmem1, hl5, hl10, hl11, hl12, hl13, hl14, hro1⟩ :=
    liSet5Call_exs s vb buf i len hmb h0 h1 h4 hile hlenb hb64
  have hout1 : s1.mem ob = some out := by rw [hmem1]; exact hmo
  have h2' : s1.locals 2 = some (.ptr ob 0) := by rw [hl12]; exact h2
  have h3' : s1.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hl13]; exact h3
  have h4' : s1.locals 4 = some (.int ⟨64, false⟩ i) := by rw [hl14]; exact h4
  obtain ⟨s2, hstore0, hmem2, hmem2vb, hfr2, hloc2, hro2⟩ :=
    liStore0_exs s1 vb ob out n i hout1 hne h2' h3' h4' hcap (by rw [hro1]; exact hro)
  have h2'' : s2.locals 2 = some (.ptr ob 0) := by rw [hloc2]; exact h2'
  have h3'' : s2.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc2]; exact h3'
  have h4'' : s2.locals 4 = some (.int ⟨64, false⟩ i) := by rw [hloc2]; exact h4'
  have h5'' : s2.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    rw [hloc2]; exact hl5
  have hie : i ≤ nextEolFrom buf i len := nextEolFrom_ge (by omega)
  have hlen2 : (splice out (n * 16) (encodeLE 8 i)).length = out.length :=
    splice_length out (n * 16) (encodeLE 8 i) (by simp [encodeLE_length]; omega)
  have hcap2 : 16 * n + 16 ≤ (splice out (n * 16) (encodeLE 8 i)).length := by
    rw [hlen2]; exact hcap
  obtain ⟨s3, hstore1, hmem3, hmem3vb, hfr3, hloc3, hro3⟩ :=
    liStore1_exs s2 vb ob (splice out (n * 16) (encodeLE 8 i)) n i
      (nextEolFrom buf i len) hmem2 hne h2'' h3'' h4'' h5'' hie hcap2 (by rw [hro2, hro1]; exact hro)
  have h3s3 : s3.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc3]; exact h3''
  have hnadd : n + 1 < 18446744073709551616 := by omega
  obtain ⟨s4, hset3, hmem4, hl34, hl30, hl31, hl32, hl44, hl45, hro4⟩ :=
    liSet3_exs s3 n h3s3 hnadd
  have h5s3 : s3.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    rw [hloc3]; exact h5''
  have h5s4 : s4.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    rw [hl45]; exact h5s3
  have h1s4 : s4.locals 1 = some (.int ⟨64, false⟩ len) := by
    rw [hl31, hloc3, hloc2, hl11]; exact h1
  have hg : EvE Gen.prog s4 (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1))
      (boolVal (decide (nextEolFrom buf i len ≥ len))) :=
    EvE.bin (EvE.var h5s4) (EvE.var h1s4) (u64_ge_val _ len)
  have hbrk : ExS Gen.prog s4
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1)) .brk .skip)
      .brk s4 := by
    refine ExS.ite (bc := decide (nextEolFrom buf i len ≥ len)) hg (tb _) ?_
    rw [if_pos (by simpa using hge)]; exact ExS.brk
  have htail : ExS Gen.prog s4
      (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1)) .brk .skip)
        (.set 4 (.bin .add (some ⟨64, false⟩)
          (.call 83 [(.var 0), (.var 5), (.var 1)])
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))))
      .brk s4 := ExS.seq_brk hbrk
  have hbody : ExS Gen.prog s liBodyStmt .brk s4 := by
    unfold liBodyStmt
    refine ExS.ite (bc := decide (i < len)) ?_ (tb _) ?_
    · exact EvE.bin (EvE.var h4) (EvE.var h1) (u64_lt_val i len)
    · rw [if_pos (by simpa using hilt)]
      exact ExS.seq hset5 (ExS.seq hstore0 (ExS.seq hstore1 (ExS.seq hset3 htail)))
  refine ⟨s4, hbody, ?_, ?_, ?_, ?_⟩
  · rw [hmem4, hmem3, writeLineAt_splice2 out n i (nextEolFrom buf i len - i) hcap]
    rw [Nat.mul_comm n 16]
  · exact hl34
  · rw [hro4, hro3, hro2, hro1]; exact hro
  · intro b hb
    rw [hmem4, hfr3 b hb, hfr2 b hb, hmem1]


/-- One loop-body iteration that continues: writes the line, calls the CRLF
    helper and advances `i`, re-establishing `LIInv`. -/
theorem liBody_cont_exs (s : State) (vb ob len start i n ocap : Nat)
    (buf out0 out : Block) (pref : List (Nat × Nat))
    (h : LIInv vb ob len start i n ocap buf out0 out pref s)
    (hstart : start ≤ len) (hocap : 16 * len ≤ ocap)
    (hne : vb ≠ ob) (hilt : i < len) (hlenb : len ≤ buf.length)
    (hb64 : buf.length < 18446744073709551616)
    (hge : ¬ nextEolFrom buf i len ≥ len) :
    ∃ s', ExS Gen.prog s liBodyStmt .normal s' ∧
      LIInv vb ob len start (crlfNext buf (nextEolFrom buf i len) len + 1) (n + 1) ocap
        buf out0 (writeLineAt out n i (nextEolFrom buf i len - i))
        (pref ++ [(i, nextEolFrom buf i len - i)]) s' ∧
      (∀ b, b ≠ ob → s'.mem b = s.mem b) := by
  rcases h with ⟨hmb, hmo, hleno, hro, h0, h1, h2, h3, h4, hile, hnle, hn, hpref, hwrite⟩
  have hlt : n < len := by
    have hlenle := lineIndexAux_length_le (b := buf) (i := start) (len := len) hstart
    have htot : (lineIndexAux buf start len).length =
        n + (lineIndexAux buf i len).length := by
      rw [hpref, List.length_append, ← hn]
    have hpos : 0 < (lineIndexAux buf i len).length := lineIndexAux_length_pos buf hilt
    omega
  have hcap : 16 * n + 16 ≤ out.length := by
    rw [hleno]
    have : 16 * n + 16 ≤ 16 * len := by omega
    omega
  obtain ⟨s1, hset5, hmem1, hl5, hl10, hl11, hl12, hl13, hl14, hro1⟩ :=
    liSet5Call_exs s vb buf i len hmb h0 h1 h4 hile hlenb hb64
  have hout1 : s1.mem ob = some out := by rw [hmem1]; exact hmo
  have h2' : s1.locals 2 = some (.ptr ob 0) := by rw [hl12]; exact h2
  have h3' : s1.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hl13]; exact h3
  have h4' : s1.locals 4 = some (.int ⟨64, false⟩ i) := by rw [hl14]; exact h4
  obtain ⟨s2, hstore0, hmem2, hmem2vb, hfr2, hloc2, hro2⟩ :=
    liStore0_exs s1 vb ob out n i hout1 hne h2' h3' h4' hcap (by rw [hro1]; exact hro)
  have h2'' : s2.locals 2 = some (.ptr ob 0) := by rw [hloc2]; exact h2'
  have h3'' : s2.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc2]; exact h3'
  have h4'' : s2.locals 4 = some (.int ⟨64, false⟩ i) := by rw [hloc2]; exact h4'
  have h5'' : s2.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    rw [hloc2]; exact hl5
  have hie : i ≤ nextEolFrom buf i len := nextEolFrom_ge (by omega)
  have hlen2 : (splice out (n * 16) (encodeLE 8 i)).length = out.length :=
    splice_length out (n * 16) (encodeLE 8 i) (by simp [encodeLE_length]; omega)
  have hcap2 : 16 * n + 16 ≤ (splice out (n * 16) (encodeLE 8 i)).length := by
    rw [hlen2]; exact hcap
  obtain ⟨s3, hstore1, hmem3, hmem3vb, hfr3, hloc3, hro3⟩ :=
    liStore1_exs s2 vb ob (splice out (n * 16) (encodeLE 8 i)) n i
      (nextEolFrom buf i len) hmem2 hne h2'' h3'' h4'' h5'' hie hcap2
      (by rw [hro2, hro1]; exact hro)
  have h3s3 : s3.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc3]; exact h3''
  have hnadd : n + 1 < 18446744073709551616 := by omega
  obtain ⟨s4, hset3, hmem4, hl34, hl30, hl31, hl32, hl44, hl45, hro4⟩ :=
    liSet3_exs s3 n h3s3 hnadd
  -- facts at s4
  have h5s4 : s4.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    rw [hl45, hloc3]; exact h5''
  have h1s4 : s4.locals 1 = some (.int ⟨64, false⟩ len) := by
    rw [hl31, hloc3, hloc2, hl11]; exact h1
  have h0s4 : s4.locals 0 = some (.ptr vb 0) := by
    rw [hl30, hloc3, hloc2, hl10]; exact h0
  have hro4f : s4.ro = false := by
    rw [hro4, hro3, hro2, hro1]; exact hro
  have hbuf4 : s4.mem vb = some buf := by
    rw [hmem4, hmem3vb, hmem2vb, hmem1]; exact hmb
  have hbreak : ExS Gen.prog s4
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1)) .brk .skip)
      .normal s4 := by
    have hg : EvE Gen.prog s4 (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1))
        (boolVal (decide (nextEolFrom buf i len ≥ len))) :=
      EvE.bin (EvE.var h5s4) (EvE.var h1s4) (u64_ge_val _ len)
    refine ExS.ite (bc := decide (nextEolFrom buf i len ≥ len)) hg (tb _) ?_
    rw [if_neg (by simpa using hge)]; exact ExS.skip
  -- helper call
  obtain ⟨sNE, hbNE, hmemNE⟩ :=
    tobj_crlf_next_refines s4.mem vb buf (nextEolFrom buf i len) len true
      hbuf4 hlenb hb64
  have hargs : EvArgs Gen.prog s4 [(.var 0), (.var 5), (.var 1)]
      [.ptr vb 0, .int ⟨64, false⟩ (nextEolFrom buf i len), .int ⟨64, false⟩ len] :=
    EvArgs.cons (EvE.var h0s4) (EvArgs.cons (EvE.var h5s4) (EvArgs.cons (EvE.var h1s4) EvArgs.nil))
  have hcall : EvE Gen.prog s4 (.call 83 [(.var 0), (.var 5), (.var 1)])
      (.int ⟨64, false⟩ (crlfNext buf (nextEolFrom buf i len) len)) :=
    EvE.call hargs (by rfl) (by simp [Gen.tobj_crlf_next]) hbNE
  have hcast1 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega))
  have hnewlt : crlfNext buf (nextEolFrom buf i len) len < len :=
    crlfNext_lt_len buf (by omega)
  have hadd2 : EvE Gen.prog s4
      (.bin .add (some ⟨64, false⟩) (.call 83 [(.var 0), (.var 5), (.var 1)])
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.int ⟨64, false⟩ (crlfNext buf (nextEolFrom buf i len) len + 1)) :=
    EvE.bin hcall hcast1 (u64_add_val _ 1 (by omega))
  let s5 : State := { s4 with locals :=
    (s4.locals.upd 4 (.int ⟨64, false⟩ (crlfNext buf (nextEolFrom buf i len) len + 1))) }
  have hset4 : ExS Gen.prog s4
      (.set 4 (.bin .add (some ⟨64, false⟩)
        (.call 83 [(.var 0), (.var 5), (.var 1)])
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) .normal s5 :=
    ExS.set hadd2
  have htail : ExS Gen.prog s4
      (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1)) .brk .skip)
        (.set 4 (.bin .add (some ⟨64, false⟩)
          (.call 83 [(.var 0), (.var 5), (.var 1)])
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .normal s5 :=
    ExS.seq hbreak hset4
  have hbody : ExS Gen.prog s liBodyStmt .normal s5 := by
    unfold liBodyStmt
    refine ExS.ite (bc := decide (i < len)) ?_ (tb _) ?_
    · exact EvE.bin (EvE.var h4) (EvE.var h1) (u64_lt_val i len)
    · rw [if_pos (by simpa using hilt)]
      exact ExS.seq hset5 (ExS.seq hstore0 (ExS.seq hstore1 (ExS.seq hset3 htail)))
  refine ⟨s5, hbody, ?_, ?_⟩
  -- invariant at s5
  have hnewi : crlfNext buf (nextEolFrom buf i len) len + 1 ≤ len := by omega
  have hn1 : n + 1 ≤ len := by omega
  have hmemout : s5.mem ob = some (writeLineAt out n i (nextEolFrom buf i len - i)) := by
    show s4.mem ob = _
    rw [hmem4, hmem3, writeLineAt_splice2 out n i (nextEolFrom buf i len - i) hcap]
    rw [Nat.mul_comm n 16]
  have hmemvb : s5.mem vb = some buf := by
    show s4.mem vb = _
    exact hbuf4
  have hloc0 : s5.locals 0 = some (.ptr vb 0) := by simp [s5]; exact h0s4
  have hloc1 : s5.locals 1 = some (.int ⟨64, false⟩ len) := by simp [s5]; exact h1s4
  have hloc2 : s5.locals 2 = some (.ptr ob 0) := by
    simp [s5]; rw [hl32, hloc3, hloc2, hl12]; exact h2
  have hloc3 : s5.locals 3 = some (.int ⟨64, false⟩ (n + 1)) := by
    simp [s5]; exact hl34
  have hloc4 : s5.locals 4 = some (.int ⟨64, false⟩
      (crlfNext buf (nextEolFrom buf i len) len + 1)) := by simp [s5]
  have hro5 : s5.ro = false := by simp [s5]; exact hro4f
  have hnpref : n + 1 = (pref ++ [(i, nextEolFrom buf i len - i)]).length := by
    simp [hn]
  have hpref5 : lineIndexAux buf start len =
      (pref ++ [(i, nextEolFrom buf i len - i)]) ++
        lineIndexAux buf (crlfNext buf (nextEolFrom buf i len) len + 1) len := by
    rw [hpref, lineIndexAux_step_decomp buf hilt hge]
    simp [List.append_assoc]
  have hleno5 : (writeLineAt out n i (nextEolFrom buf i len - i)).length = ocap := by
    rw [writeLineAt_length out n i (nextEolFrom buf i len - i) hcap, hleno]
  have hwrite5 : writeLineAt out n i (nextEolFrom buf i len - i) =
      writeLinesAt out0 0 (pref ++ [(i, nextEolFrom buf i len - i)]) := by
    rw [writeLinesAt_append, ← hwrite]
    rw [show 0 + pref.length = n by omega]
    rfl
  · exact ⟨hmemvb, hmemout, hleno5, hro5, hloc0, hloc1, hloc2, hloc3, hloc4,
      hnewi, hn1, hnpref, hpref5, hwrite5⟩
  · intro b hb
    show s4.mem b = s.mem b
    rw [hmem4, hfr3 b hb, hfr2 b hb, hmem1]

/-- Loop body when the guard is false: exits immediately. -/
theorem liBody_guard_false_exs (s : State) (i len : Nat)
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (h1 : s.locals 1 = some (.int ⟨64, false⟩ len))
    (hile : len ≤ i) :
    ∃ s', ExS Gen.prog s liBodyStmt .brk s' ∧ s' = s := by
  refine ⟨s, ?_, rfl⟩
  unfold liBodyStmt
  refine ExS.ite (bc := decide (i < len)) ?_ (tb _) ?_
  · exact EvE.bin (EvE.var h4) (EvE.var h1) (u64_lt_val i len)
  · rw [if_neg (by simp [show ¬ i < len by omega])]; exact ExS.brk

/-- The line-index loop from `LIInv`: returns with `count = #lines`. -/
theorem lineIndex_loop_exs (vb ob len start ocap : Nat) (buf : Block) :
    ∀ (k : Nat) (s : State) (i n : Nat) (out0 out : Block) (pref : List (Nat × Nat)),
      LIInv vb ob len start i n ocap buf out0 out pref s →
      start ≤ len → 16 * len ≤ ocap → vb ≠ ob → len ≤ buf.length →
      buf.length < 18446744073709551616 → len - i = k →
      ∃ s', ExS Gen.prog s Gen.tobj_build_line_index_core_loop0 .normal s' ∧
        s'.locals 3 = some (.int ⟨64, false⟩ (lineIndexAux buf start len).length) ∧
        s'.ro = false ∧
        s'.mem ob = some (writeLinesAt out0 0 (lineIndexAux buf start len)) ∧
        (∀ b, b ≠ ob → s'.mem b = s.mem b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s i n out0 out pref hLI hstart hocap hne hlenb hb64 hk
    rw [liLoop_ast]
    rcases hLI with ⟨hmb, hmo, hleno, hro, h0, h1, h2, h3, h4, hile, hnle, hn, hpref, hwrite⟩
    by_cases hguard : len ≤ i
    · have hb := liBody_guard_false_exs s i len h4 h1 hguard
      obtain ⟨s1, hbody, hs1⟩ := hb
      have hnil : lineIndexAux buf i len = [] := by rw [lineIndexAux_nil]; omega
      have hcnt : n = (lineIndexAux buf start len).length := by
        rw [hpref, hnil, List.append_nil, ← hn]
      have hpreffull : pref = lineIndexAux buf start len := by
        have h' : lineIndexAux buf start len = pref := by
          rw [hpref, hnil, List.append_nil]
        exact h'.symm
      refine ⟨s1, ExS.loop_brk hbody, ?_, ?_, ?_, ?_⟩
      · rw [hs1, ← hcnt]; exact h3
      · rw [hs1]; exact hro
      · rw [hs1, hmo, hwrite, hpreffull]
      · intro b hb; rw [hs1]
    · have hilt : i < len := by omega
      by_cases hge : nextEolFrom buf i len ≥ len
      · obtain ⟨s1, hbody, hmem, hloc3, hro1, hfrB⟩ :=
          liBody_break_exs s vb ob len start i n ocap buf out0 out pref
            ⟨hmb, hmo, hleno, hro, h0, h1, h2, h3, h4, hile, hnle, hn, hpref, hwrite⟩
            hstart hocap hne hilt hlenb hb64 hge
        have hcnt : n + 1 = (lineIndexAux buf start len).length := by
          have hbr := lineIndexAux_break_decomp buf hilt hge
          rw [hpref, hbr, List.length_append, hn]; simp
        have hwriteB : writeLineAt out n i (nextEolFrom buf i len - i) =
            writeLinesAt out0 0 (lineIndexAux buf start len) := by
          rw [hpref, lineIndexAux_break_decomp buf hilt hge]
          rw [writeLinesAt_append, ← hwrite, show 0 + pref.length = n by omega]
          rfl
        refine ⟨s1, ExS.loop_brk hbody, ?_, hro1, ?_, hfrB⟩
        · rw [← hcnt]; exact hloc3
        · rw [hmem, hwriteB]
      · obtain ⟨s1, hbody, hLI', hfrC⟩ :=
          liBody_cont_exs s vb ob len start i n ocap buf out0 out pref
            ⟨hmb, hmo, hleno, hro, h0, h1, h2, h3, h4, hile, hnle, hn, hpref, hwrite⟩
            hstart hocap hne hilt hlenb hb64 hge
        have hk' : len - (crlfNext buf (nextEolFrom buf i len) len + 1) < k := by
          have hgt : i < crlfNext buf (nextEolFrom buf i len) len + 1 := by
            have := crlfNext_ge buf (nextEolFrom buf i len) len
            have := nextEolFrom_ge (b := buf) (i := i) (len := len) (by omega)
            omega
          omega
        obtain ⟨s2, hloop, hloc2, hro2, hmem2, hfr2loop⟩ :=
          ih (len - (crlfNext buf (nextEolFrom buf i len) len + 1)) hk'
            s1 (crlfNext buf (nextEolFrom buf i len) len + 1) (n + 1)
            out0 (writeLineAt out n i (nextEolFrom buf i len - i))
            (pref ++ [(i, nextEolFrom buf i len - i)]) hLI'
            hstart hocap hne hlenb hb64 rfl
        refine ⟨s2, ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop, hloc2, hro2, hmem2, ?_⟩
        intro b hb
        rw [hfr2loop b hb, hfrC b hb]


end Obj.C.Proofs
