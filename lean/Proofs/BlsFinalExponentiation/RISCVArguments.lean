import Proofs.BlsFinalExponentiation.Arguments
import Proofs.BlsFinalExponentiation.RISCVFragments

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append)
open Crypto.Poly1305.RISCV64 (scalar)

def assign (d : Reg) (a : Argument) := address d (baseReg a) a.offset

def widthOf (code : List RVOp) := (code.map Crypto.AES128CTR.RISCV64.Op.width).sum

structure Assigned (d : Reg) (a : Argument) (s t : CPU) : Prop where
  value : t.reg d = s.reg (baseReg a) + BitVec.ofNat 64 a.offset
  keep : ∀ i, i ≠ d → i ≠ 31#5 → t.reg i = s.reg i
  pc : t.pc = s.pc + BitVec.ofNat 64 (widthOf (assign d a))
  mem : t.mem = s.mem

private theorem zero_reg (s : CPU) : s.reg 0#5 = 0#64 := reg_zero s

set_option maxHeartbeats 4000000 in
theorem assign_effect (s : CPU) (d : Reg) (a : Argument) (nz : d ≠ 0#5) :
    Assigned d a s (runDecoded (assign d a) s) := by
  have spare : baseReg a ≠ 31#5 ∧ baseReg a ≠ 0#5 := by
    cases a <;> rename_i i <;> cases i <;> decide
  have range : a.offset < 2048 ∨ a.offset = 2304 := by
    cases a <;> rename_i i <;> cases i <;> decide
  by_cases low : a.offset < 2048
  · have effect : runDecoded (assign d a) s =
        (s.advance (widthOf (assign d a))).put d (s.reg (baseReg a) + BitVec.ofNat 64 a.offset) := by
      unfold assign address
      split
      · rename_i zero
        change (s.advance 2).put d (s.reg 0#5 + s.reg (baseReg a)) = _
        rw [zero, zero_reg, BitVec.zero_add, BitVec.add_zero]
        rfl
      · rfl
    rw [effect]
    refine ⟨by simp [nz], ?_, rfl, rfl⟩
    intro i hd _
    by_cases z : i = 0#5 <;> simp [zero_reg, hd, z]
  · have big := range.resolve_left low
    let t := (s.advance 2).put 31#5 (s.reg 0#5 + 9#64)
    let u := (t.advance 2).put 31#5 (t.reg 31#5 <<< (8#6).toNat)
    have effect : runDecoded (assign d a) s =
        (u.advance 4).put d (u.reg (baseReg a) + u.reg 31#5) := by
      unfold assign
      rw [big]
      rfl
    rw [effect]
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp (config := {decide := true}) [zero_reg, t, u, spare.1, spare.2, nz, big]
    · intro i hd hs
      by_cases z : i = 0#5 <;> simp [zero_reg, u, t, hd, hs, z]
    · unfold assign
      rw [big]
      change s.pc + 2#64 + 2#64 + 4#64 = s.pc + 8#64
      simp [BitVec.add_assoc]

def callArguments (site : Site) (s : CPU) := runDecoded (arguments site) s

structure Prepared (site : Site) (s t : CPU) : Prop where
  src : t.reg 10#5 = s.reg (baseReg site.arg0) + BitVec.ofNat 64 site.arg0.offset
  middle : t.reg 11#5 = s.reg (baseReg site.arg1) + BitVec.ofNat 64 site.arg1.offset
  last : ∀ b, site.arg2 = some b → t.reg 12#5 = s.reg (baseReg b) + BitVec.ofNat 64 b.offset
  keep : ∀ i, i ≠ 10#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 31#5 → t.reg i = s.reg i
  mem : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (argumentBytes site)

theorem args_code (site : Site) : arguments site =
    assign 10#5 site.arg0 ++ (assign 11#5 site.arg1 ++
      match site.arg2 with | none => [] | some b => assign 12#5 b) := by
  rw [arguments, Site.args]
  cases site.arg2 <;> simp [assign]

theorem base_safe (a : Argument) : baseReg a ≠ 10#5 ∧ baseReg a ≠ 11#5 ∧ baseReg a ≠ 31#5 := by
  cases a <;> rename_i i <;> cases i <;> decide

private theorem prepared {site : Site} {s t u : CPU}
    (h : Assigned 10#5 site.arg0 s t) (k : Assigned 11#5 site.arg1 t u) :
    Prepared site s (runDecoded (match site.arg2 with | none => [] | some b => assign 12#5 b) u) := by
  have mid := h.keep _ (base_safe site.arg1).1 (base_safe site.arg1).2.2
  have src := k.keep 10#5 (by decide) (by decide)
  cases tag : site.arg2 with
  | none =>
    change Prepared site s u
    refine ⟨src.trans h.value, k.value.trans (by rw [mid]), ?_, ?_, k.mem.trans h.mem, ?_⟩
    · intro b e
      rw [tag] at e
      cases e
    · intro i a b _ d
      exact (k.keep i b d).trans (h.keep i a d)
    · rw [k.pc, h.pc, argumentBytes, args_code, tag]
      simp [widthOf, BitVec.ofNat_add, BitVec.add_assoc]
  | some a =>
    let v := runDecoded (assign 12#5 a) u
    have j : Assigned 12#5 a u v := assign_effect _ _ _ (by decide)
    change Prepared site s v
    refine ⟨(j.keep 10#5 (by decide) (by decide)).trans (src.trans h.value),
      (j.keep 11#5 (by decide) (by decide)).trans (k.value.trans (by rw [mid])), ?_, ?_,
      j.mem.trans (k.mem.trans h.mem), ?_⟩
    · intro b e
      obtain rfl := Option.some.inj (tag.symm.trans e)
      obtain ⟨x,y,z⟩ := base_safe a
      rw [j.value, k.keep _ y z, h.keep _ x z]
    · intro i x y z w
      exact (j.keep i z w).trans ((k.keep i y w).trans (h.keep i x w))
    · rw [j.pc, k.pc, h.pc, argumentBytes, args_code, tag]
      simp [widthOf, BitVec.ofNat_add, BitVec.add_assoc]

theorem prepare (site : Site) (s : CPU) : Prepared site s (callArguments site s) := by
  rw [callArguments, args_code, run_append, run_append]
  exact prepared (assign_effect s 10#5 site.arg0 (by decide)) (assign_effect _ 11#5 site.arg1 (by decide))

theorem call_state (site : Site) (offset : Nat) (s : CPU) :
    (call site offset).step s =
      { (s.put 1#5 (s.pc + 4#64)) with
        pc := s.pc + BitVec.ofInt 64 (site.op.riscvDelta - offset) } := rfl

theorem call_pc (site : Site) {offset : Nat} {base : Addr} {atCall : CPU}
    (pc : atCall.pc = base + BitVec.ofNat 64 offset) :
    ((call site offset).step atCall).pc = base + BitVec.ofInt 64 site.op.riscvDelta := by
  rw [call_state]
  change atCall.pc + _ = base + _
  rw [pc, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

end Crypto.BlsFinalExponentiation.RISCV64
