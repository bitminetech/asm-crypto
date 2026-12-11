import Proofs.Ed25519PointMul.X86Scope

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)

inductive LocalControl : Instr → Prop where
  | shift : LocalControl mulScalarShift
  | dec (width : Size) (reg : GPR) (len : Nat) : LocalControl ⟨.un .dec width (.reg reg), len⟩
  | branch (cond : Cc) (disp : Val) (len : Nat) : LocalControl ⟨.jcc cond disp, len⟩

set_option maxHeartbeats 1800000 in
private theorem LocalControl.native {i : Instr} (control : LocalControl i) (s : Cpu) (live : s.ms = none) :
    NativeForm s i [] := by
  refine .control rfl ?_ ?_ ?_
  · intro m
    cases control with
    | shift =>
      simp [mulScalarShift, step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit]
      split <;> rfl
    | dec width reg len =>
      rw [step_dec_reg width reg (s := s) (len := len) live,
        step_dec_reg width reg (s := {s with mem := m}) (len := len) live]
      rfl
    | branch cond disp len =>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked]
      by_cases taken : cond.eval s.flags = true <;>
        by_cases target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true <;>
          simp [taken, target]
  · cases control with
    | shift =>
      simp [mulScalarShift, step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit]
      split <;> rfl
    | dec width reg len =>
      rw [step_dec_reg width reg (s := s) (len := len) live]
    | branch cond disp len =>
      simp [step, Cpu.stopped, live, Cpu.halt, Cpu.setRip, Cpu.setRipChecked]
      by_cases taken : cond.eval s.flags = true <;>
        by_cases target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true <;>
          simp [taken, target]
  · cases control with
    | shift =>
      simp [mulScalarShift, step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.undefBit, platformState]
      split <;> simp
      unfold Flags.shiftFlags
      repeat' split <;> rfl
    | dec width reg len =>
      rw [step_dec_reg width reg (s := s) (len := len) live]
      rfl
    | branch cond disp len =>
      exact (Crypto.Ed25519.FePow.X86_64.LinkedForm.branch cond disp len rfl).platform s live

theorem replayControl {base : Val} {s : Cpu} {auth : Authority} {i : Instr}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (off : Nat) (fit : off + i.len ≤ byteLength pointMulImage) (small : off < 2^64)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (decoded : decodeAt pointDecode pointMulImage off = some i) (kind : LocalControl i) :
    NativePath base auth s [(s.rip, i, [])] (step i s) := by
  refine .step live (.wrapper (fetch_loaded text pc small decoded)) (kind.native s live) ⟨?_, by simp⟩ (.nil _)
  rintro p ⟨j, bound, rfl⟩
  change j < i.len at bound
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code.code _ (by omega)

end Crypto.Ed25519.PointMul.X86_64
