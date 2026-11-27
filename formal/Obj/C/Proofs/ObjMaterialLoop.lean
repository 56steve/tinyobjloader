import Obj.C.Proofs.ObjMaterialSearch
namespace Obj.C.Proofs
open Obj.C Obj

theorem ms_loop (m : Mem) (sb kb ko cnt : Nat)
    (cmp : Nat → Int) (vb vo : Nat → Nat) (recKey recVal : Expr)
    (hcmprange : ∀ mid, -2147483648 ≤ cmp mid ∧ cmp mid ≤ 2147483647)
    (hkey : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 1 = some (.ptr kb ko) → s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s (.call 11 [recKey, (.var 1)])
          (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp mid))))
    (hval : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s recVal (.ptr (vb mid) (vo mid)))
    (hcnt : cnt < 18446744073709551616)
    (lo0 hi0 : Nat) :
    ∀ k lo hi (t : State), t.mem = m → t.ro = false →
      t.locals 0 = some (.ptr sb 0) → t.locals 1 = some (.ptr kb ko) →
      t.locals 2 = some (.int u64 lo) → t.locals 3 = some (.int u64 hi) →
      lo ≤ hi → hi ≤ cnt → hi - lo = k →
      matSearch cmp vb vo lo0 hi0 = matSearch cmp vb vo lo hi →
      (∃ loE hiE t', ExS Gen.prog t (.loop (msLoopBody recKey recVal) .skip) .normal t' ∧
          t'.mem = m ∧ t'.ro = false ∧ t'.locals 2 = some (.int u64 loE) ∧
          t'.locals 3 = some (.int u64 hiE) ∧ ¬ loE < hiE ∧
          matSearch cmp vb vo lo0 hi0 = none)
      ∨ (∃ mid t', ExS Gen.prog t (.loop (msLoopBody recKey recVal) .skip)
          (.ret (some (.ptr (vb mid) (vo mid)))) t' ∧ t'.mem = m ∧
          matSearch cmp vb vo lo0 hi0 = some (vb mid, vo mid)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro lo hi t htm hro t0 t1 t2 t3 hle hhc hk heq
    by_cases hlt : lo < hi
    · have hhi64 : hi < 18446744073709551616 := by omega
      have hltE : EvE Gen.prog t (.bin .lt (some u64) (.var 2) (.var 3)) (boolVal true) := by
        have := EvE.bin (p := Gen.prog) (EvE.var t2) (EvE.var t3) (u64_lt_val lo hi)
        have hd : decide (lo < hi) = true := by simp [hlt]
        rw [hd] at this
        exact this
      have hmid := ms_mid_ev t lo hi t2 t3 hle hhi64
      let md := lo + (hi - lo) / 2
      let s4 : State := { t with locals := t.locals.upd 4 (.int u64 md) }
      have hset4 : ExS Gen.prog t (.set 4 msMidExpr) .normal s4 := ExS.set hmid
      have s4_mem : s4.mem = m := htm
      have s4_0 : s4.locals 0 = some (.ptr sb 0) := by simp [s4, Locals.upd, t0]
      have s4_1 : s4.locals 1 = some (.ptr kb ko) := by simp [s4, Locals.upd, t1]
      have s4_4 : s4.locals 4 = some (.int u64 md) := by simp [s4, Locals.upd]
      have hcallEv := hkey md s4 s4_mem s4_0 s4_1 s4_4
      let s5 : State := { s4 with locals := s4.locals.upd 5 (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp md))) }
      have hset5 : ExS Gen.prog s4 (.set 5 (.call 11 [recKey, (.var 1)])) .normal s5 := ExS.set hcallEv
      have s5_mem : s5.mem = m := htm
      have s5_0 : s5.locals 0 = some (.ptr sb 0) := by simp [s5, Locals.upd, s4_0]
      have s5_4 : s5.locals 4 = some (.int u64 md) := by simp [s5, Locals.upd, s4_4]
      have s5_ro : s5.ro = false := hro
      have hwr : IntTy.wrap ⟨32, true⟩ (cmp md) < 4294967296 := by
        simp [IntTy.wrap, IntTy.modulus]; omega
      have heqEv : EvE Gen.prog s5
          (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
          (boolVal (decide (cmp md = 0))) := by
        have hb := EvE.bin (p := Gen.prog) (EvE.var (show s5.locals 5 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp md))) from by simp [s5, Locals.upd]))
          (EvE.const _) (evalBin_eq_i32_wide (IntTy.wrap ⟨32, true⟩ (cmp md)) 0 hwr (by omega))
        have hdec : decide (IntTy.wrap ⟨32, true⟩ (cmp md) = 0) = decide (cmp md = 0) := by
          congr 1; exact propext (i32_wrap_zero (hcmprange md))
        simpa [hdec] using hb
      by_cases hz : cmp md = 0
      · have hzt : truthy (boolVal (decide (cmp md = 0))) = .ok true := by
          simp [truthy, boolVal, hz]
        have hretEv := hval md s5 s5_mem s5_0 s5_4
        have hite1 : ExS Gen.prog s5
            (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
              (.ret (some recVal)) .skip)
            (.ret (some (.ptr (vb md) (vo md)))) s5 :=
          ExS.ite (p := Gen.prog) (s := s5) heqEv (bc := true) hzt (ExS.ret hretEv)
        have hinner : ExS Gen.prog s4
            (.seq (.set 5 (.call 11 [recKey, (.var 1)]))
              (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.ret (some recVal)) .skip)
                (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
                  (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
                  (.set 3 (.var 4)))))
            (.ret (some (.ptr (vb md) (vo md)))) s5 :=
          ExS.seq hset5 (ExS.seq_ret hite1)
        have hbody : ExS Gen.prog t (msLoopBody recKey recVal)
            (.ret (some (.ptr (vb md) (vo md)))) s5 := by
          rw [msLoopBody]
          exact ExS.ite (p := Gen.prog) (s := t) hltE (bc := true) (by rfl) (ExS.seq hset4 hinner)
        have hms : matSearch cmp vb vo lo hi = some (vb md, vo md) := by
          have hz' : cmp (lo + (hi - lo) / 2) = 0 := by simpa [md] using hz
          have := matSearch_zero (cmp := cmp) (vb := vb) (vo := vo) hlt hz'
          simpa [md] using this
        refine Or.inr ⟨md, s5, ExS.loop_ret hbody, s5_mem, ?_⟩
        rw [heq, hms]
      · have hzt : truthy (boolVal (decide (cmp md = 0))) = .ok false := by
          simp [truthy, boolVal, hz]
        have hite1 : ExS Gen.prog s5
            (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
              (.ret (some recVal)) .skip) .normal s5 :=
          ExS.ite (p := Gen.prog) (s := s5) heqEv (bc := false) hzt
            (ExS.skip (p := Gen.prog) (s := s5))
        have hltEv : EvE Gen.prog s5
            (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (boolVal (decide (cmp md < 0))) := by
          have hb := EvE.bin (p := Gen.prog) (EvE.var (show s5.locals 5 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp md))) from by simp [s5, Locals.upd]))
            (EvE.const _) (evalBin_lt_i32_val (IntTy.wrap ⟨32, true⟩ (cmp md)) 0)
          have hdec : decide (IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp md))
                < IntTy.toInt ⟨32, true⟩ 0) = decide (cmp md < 0) := by
            congr 1
            rw [i32_wrap_toInt (hcmprange md)]
            simp [IntTy.toInt]
          simpa [hdec] using hb
        by_cases hltc : cmp md < 0
        · have hltt : truthy (boolVal (decide (cmp md < 0))) = .ok true := by
            simp [truthy, boolVal, hltc]
          have hadd : EvE Gen.prog s5
              (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
              (.int u64 (md + 1)) :=
            EvE.bin (EvE.var s5_4) (EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega)))
              (u64_add_val md 1 (by omega))
          let s2 : State := { s5 with locals := s5.locals.upd 2 (.int u64 (md + 1)) }
          have hset2 : ExS Gen.prog s5
              (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
              .normal s2 := ExS.set hadd
          have hite2 : ExS Gen.prog s5
              (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
                (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
                (.set 3 (.var 4))) .normal s2 :=
            ExS.ite (p := Gen.prog) (s := s5) hltEv (bc := true) hltt hset2
          have hinner : ExS Gen.prog s4
              (.seq (.set 5 (.call 11 [recKey, (.var 1)]))
                (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.ret (some recVal)) .skip)
                  (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
                    (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
                    (.set 3 (.var 4))))) .normal s2 :=
            ExS.seq hset5 (ExS.seq hite1 hite2)
          have hbody : ExS Gen.prog t (msLoopBody recKey recVal) .normal s2 := by
            rw [msLoopBody]
            exact ExS.ite (p := Gen.prog) (s := t) hltE (bc := true) (by rfl) (ExS.seq hset4 hinner)
          have h2mem : s2.mem = m := htm
          have h20 : s2.locals 0 = some (.ptr sb 0) := by simp [s2, Locals.upd, s5_0]
          have h21 : s2.locals 1 = some (.ptr kb ko) := by simp [s2, Locals.upd, s5, s4, Locals.upd, t1]
          have h22 : s2.locals 2 = some (.int u64 (md + 1)) := by simp [s2, Locals.upd]
          have h23 : s2.locals 3 = some (.int u64 hi) := by simp [s2, Locals.upd, s5, s4, Locals.upd, t3]
          have h2ro : s2.ro = false := hro
          have hltmid : md < hi := by simpa [md] using matSearch_mid_lt hlt
          have hle2 : md + 1 ≤ hi := by omega
          have hdecr : hi - (md + 1) < k := by omega
          have heq2 : matSearch cmp vb vo lo0 hi0 = matSearch cmp vb vo (md + 1) hi := by
            rw [heq]
            simpa [md] using matSearch_up (cmp := cmp) (vb := vb) (vo := vo) hlt hz hltc
          rcases ih (hi - (md + 1)) hdecr (md + 1) hi s2 h2mem h2ro h20 h21 h22 h23 hle2 hhc rfl heq2 with
            ⟨loE, hiE, tE, hloopN, hmemE, hroE, hl2, hl3, hneE, hnone⟩ | ⟨midE, tE, hloopR, hmemE, hsome⟩
          · exact Or.inl ⟨loE, hiE, tE,
              ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s2)) hloopN,
              hmemE, hroE, hl2, hl3, hneE, hnone⟩
          · exact Or.inr ⟨midE, tE,
              ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s2)) hloopR, hmemE, hsome⟩
        · have hltf : truthy (boolVal (decide (cmp md < 0))) = .ok false := by
            simp [truthy, boolVal, hltc]
          let s3 : State := { s5 with locals := s5.locals.upd 3 (.int u64 md) }
          have hset3 : ExS Gen.prog s5 (.set 3 (.var 4)) .normal s3 := ExS.set (EvE.var s5_4)
          have hite2 : ExS Gen.prog s5
              (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
                (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
                (.set 3 (.var 4))) .normal s3 :=
            ExS.ite (p := Gen.prog) (s := s5) hltEv (bc := false) hltf hset3
          have hinner : ExS Gen.prog s4
              (.seq (.set 5 (.call 11 [recKey, (.var 1)]))
                (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (.ret (some recVal)) .skip)
                  (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
                    (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
                    (.set 3 (.var 4))))) .normal s3 :=
            ExS.seq hset5 (ExS.seq hite1 hite2)
          have hbody : ExS Gen.prog t (msLoopBody recKey recVal) .normal s3 := by
            rw [msLoopBody]
            exact ExS.ite (p := Gen.prog) (s := t) hltE (bc := true) (by rfl) (ExS.seq hset4 hinner)
          have h3mem : s3.mem = m := htm
          have h30 : s3.locals 0 = some (.ptr sb 0) := by simp [s3, Locals.upd, s5_0]
          have h31 : s3.locals 1 = some (.ptr kb ko) := by simp [s3, Locals.upd, s5, s4, Locals.upd, t1]
          have h32 : s3.locals 2 = some (.int u64 lo) := by simp [s3, Locals.upd, s5, s4, Locals.upd, t2]
          have h33 : s3.locals 3 = some (.int u64 md) := by simp [s3, Locals.upd]
          have h3ro : s3.ro = false := hro
          have hle3 : lo ≤ md := by simpa [md] using Nat.le_add_right lo ((hi - lo) / 2)
          have hltmid : md < hi := by simpa [md] using matSearch_mid_lt hlt
          have hdecr : md - lo < k := by omega
          have heq3 : matSearch cmp vb vo lo0 hi0 = matSearch cmp vb vo lo md := by
            rw [heq]
            simpa [md] using matSearch_down (cmp := cmp) (vb := vb) (vo := vo) hlt hz hltc
          rcases ih (md - lo) hdecr lo md s3 h3mem h3ro h30 h31 h32 h33 hle3 (by omega) rfl heq3 with
            ⟨loE, hiE, tE, hloopN, hmemE, hroE, hl2, hl3, hneE, hnone⟩ | ⟨midE, tE, hloopR, hmemE, hsome⟩
          · exact Or.inl ⟨loE, hiE, tE,
              ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s3)) hloopN,
              hmemE, hroE, hl2, hl3, hneE, hnone⟩
          · exact Or.inr ⟨midE, tE,
              ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s3)) hloopR, hmemE, hsome⟩
    · have hle' : lo = hi := by omega
      have hltF : EvE Gen.prog t (.bin .lt (some u64) (.var 2) (.var 3)) (boolVal false) := by
        have := EvE.bin (p := Gen.prog) (EvE.var t2) (EvE.var t3) (u64_lt_val lo hi)
        have hd : decide (lo < hi) = false := by simp [hlt]
        rw [hd] at this
        exact this
      have hb : ExS Gen.prog t (msLoopBody recKey recVal) .brk t := by
        rw [msLoopBody]
        exact ExS.ite (p := Gen.prog) (s := t) hltF (bc := false) (by rfl) ExS.brk
      have hstop : matSearch cmp vb vo lo hi = none :=
        matSearch_stop (cmp := cmp) (vb := vb) (vo := vo) hlt
      refine Or.inl ⟨lo, hi, t, ExS.loop_brk hb, htm, hro, t2, t3, by omega, ?_⟩
      rw [heq, hstop]

end Obj.C.Proofs
