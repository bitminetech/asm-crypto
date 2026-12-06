import Proofs.Ed25519PublicKey.X86CallerPointCoreReturn

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)
open Crypto.X86_64 (byteView)

private theorem fieldArgument_keeps {s t : Cpu} (arg : DataArg)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (output : s.regs.get .rbx = t.regs.get .rbx) :
    fieldArgument arg s = fieldArgument arg t := by
  cases arg <;> simp [fieldArgument, stack, output]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerPointFieldSequence_frame {windows root auth op s}
    (setup : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op s))
    (pc : (pointOperands op s).rip = imageBase windows root (pointRoutine op) + BitVec.ofNat 64 (pointCoreArgumentPC op))
    (live : (pointOperands op s).ms = none) (n : Nat) (fit : n ≤ (pointCallList op).length)
    (p : Val)
    (destination : ∀ i : Fin (pointCallList op).length,
      32 ≤ (p - fieldArgument (callAt op i).destination (pointOperands op s)).toNat)
    (link : 8 ≤ (p - ((pointOperands op s).regs.get .rsp - 8#64)).toNat)
    (scratch : 64 ≤ (p - ((pointOperands op s).regs.get .rsp - 80#64)).toNat) :
    (pointFieldPrefix op s n).regs.get .rsp = (pointOperands op s).regs.get .rsp ∧
    (pointFieldPrefix op s n).regs.get .rbx = (pointOperands op s).regs.get .rbx ∧
    (byteView (pointFieldPrefix op s n).mem).cells p = (byteView (pointOperands op s).mem).cells p := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨sp, out, keep⟩ := ih (by omega)
    have room : n < (pointCallList op).length := by omega
    let i : Fin (pointCallList op).length := ⟨n, room⟩
    obtain ⟨stage, _, _⟩ := callerPointFieldSequence setup pc live n (by omega)
    obtain ⟨place, operand, _, _⟩ := callerPointFieldStep op i stage
    have result := pointField_result place operand
    have step : pointFieldPrefix op s (n + 1) = fieldCallReturned op i (pointFieldPrefix op s n) := by
      rw [pointFieldPrefix, dif_pos room]
    rw [step]
    refine ⟨result.stack.trans sp, result.result.trans out, ?_⟩
    exact (result.outside p (by rw [fieldArgument_keeps _ sp out]; exact destination i)
      (by rw [sp]; exact link) (fun _ => by rw [sp]; exact scratch)).trans keep

end Crypto.Ed25519.PublicKey.X86_64
