import Proofs.KzgCellChallenge.RISCVHashSchedule

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

theorem sha_placement {image : Image} {base : Addr} {c : FullInvocation image base}
    {s inner out : CPU} {head sha : List (List Access)}
    (ran : NativeHashLinked c.toInvocation s inner out head sha) (place : c.Placement)
    (before : SharedFrame c inner) :
    CallerPlacement (shaBase image base) inner (c.args.input 0).bytes ∧
      ∀ p, (callBorrow (shaBase image base) inner (c.args.input 0).bytes).protected p →
        c.toInvocation.scope.protected p := by
  let work := c.args.work (c.cpu.reg 12#5)
  let frameArea := frame c.cpu
  let text := callerImage (shaBase image base)
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) frameArea := by simp [work, exclusive]
  have fm : frameArea ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) frameArea := by simp [exclusive]
  have tm : text ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [text, shared, codeRegions]
  have workValid := c.geometry.valid _ (List.mem_append_right _ wm)
  have frameValid := c.geometry.valid _ (List.mem_append_right _ fm)
  have workAt := place.ram work (List.mem_append_right _ wm)
  have frameAt := place.ram frameArea (List.mem_append_right _ fm)
  have textAt := place.ram text (List.mem_append_left _ tm)
  have stack := sha_stack ran.abi
  have stk : entryStack inner = frameArea.base := by
    have h := congrArg Region.base stack
    simpa [regionSlice] using h
  have output : callerOutput inner = c.args.digest (c.cpu.reg 12#5) :=
    congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) ran.abi.output
  have input : callerInput inner (c.args.input 0).bytes = c.args.input (c.cpu.reg 12#5) := by
    unfold callerInput Inputs.input input regionSlice workspace
    have inputReg : inner.reg (10 : Reg) = c.cpu.reg 12#5 := ran.abi.input
    rw [inputReg]
    simp only [BitVec.add_zero]
  have fits : (c.args.input 0).bytes + 32 ≤ work.bytes := Nat.le_refl _
  refine ⟨⟨?_, ?_, ?_, textAt, ?_⟩, ?_⟩
  · change RAMWindow (inner.reg 10#5) _
    rw [ran.abi.input]
    exact workAt.prefix (by omega)
  · change RAMWindow (inner.reg 11#5) 32
    rw [ran.abi.output]
    exact workAt.offset fits (by decide)
  · rw [stk]
    exact frameAt.prefix (by change 480 ≤ 592; decide)
  · unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm before.permissions (·.x) _ _]
    exact place.hashExecutable
  · intro p consumes
    rcases consumes with (message | imageByte) | (scratch | outputByte)
    · rw [input] at message
      exact .inr ⟨_, wm, input_inside workValid p message⟩
    · exact .inl ⟨_, tm, imageByte⟩
    · rw [stack] at scratch
      exact .inr ⟨_, fm, regionSlice_inside _ _ _ frameValid (by change _ ≤ 592; decide) p scratch⟩
    · rw [output] at outputByte
      exact .inr ⟨_, wm, digest_inside workValid p outputByte⟩

end Crypto.Kzg.CellChallenge.RISCV64
