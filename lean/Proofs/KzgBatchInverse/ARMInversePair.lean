import Proofs.KzgBatchInverse.ARMInverse
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.FrInverse.Qualified.ARM64.Serial
open Crypto.Kzg.FrInverse.Qualified.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)
open Crypto.Kzg.FrPow.ARM64 (declared_instruction)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

private theorem lift_child {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.Kzg.FrPow.ARM64.imageAt (power base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s running => exact .nil s running
  | @step before after op region tail kind running site fetched _ ih =>
      exact @LinkedExecution.step Image (imageAt base) before after op (.child region) tail
        kind running site fetched ih

private theorem prefix_path {base : Word} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (prefixTrace c.cpu) c.child.cpu := by
  have live : c.cpu.status = .Running := by
    have h := c.child.ready
    rw [c.childCPU] at h
    exact h
  have site0 : (inverseImage base).fetch c.cpu.pc = some moveResult :=
    declared_instruction arm64Prefix base c.cpu.pc 0 moveResult (by rw [c.pc, BitVec.sub_self]; rfl) (by decide +kernel)
  have site4 : (inverseImage base).fetch (moved c.cpu).pc = some setExponent :=
    declared_instruction arm64Prefix base (moved c.cpu).pc 4 setExponent
      (by change (c.cpu.pc + 4#64 - base).toNat = 4; rw [c.pc, address_delta]; rfl)
      (by decide +kernel)
  have site8 : (inverseImage base).fetch (loaded c.cpu).pc = some transfer :=
    declared_instruction arm64Prefix base (loaded c.cpu).pc 8 transfer
      (by change (c.cpu.pc + 4#64 + 4#64 - base).toNat = 8
          rw [c.pc, BitVec.add_assoc, address_delta]; rfl)
      (by decide +kernel)
  refine @LinkedExecution.step Image (imageAt base) c.cpu c.child.cpu moveResult .inverse _
    (.localStep (by decide +kernel)) live site0 (loaded_fetch_of_fetch c.code site0) ?_
  refine @LinkedExecution.step Image (imageAt base) (moved c.cpu) c.child.cpu setExponent .inverse _
    (.localStep (by decide +kernel)) live site4 (loaded_fetch_of_fetch c.code site4) ?_
  refine @LinkedExecution.step Image (imageAt base) (loaded c.cpu) c.child.cpu transfer .inverse _
    (.localStep (by decide +kernel)) live site8 (loaded_fetch_of_fetch c.code site8) ?_
  change LinkedExecution (imageAt base) (entered c.cpu) [] c.child.cpu
  rw [← c.childCPU]
  exact .nil _ c.child.ready


theorem paired {base : Word} (a b : Invocation base)
    (stack : a.cpu.sp = b.cpu.sp)
    (input : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (output : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ events, events.length ≤ stepBound ∧
      LinkedExecution (imageAt base) a.cpu events (Crypto.Kzg.FrPow.ARM64.powerResult a.child.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (Crypto.Kzg.FrPow.ARM64.powerResult b.child.cpu) := by
  have ex : Crypto.Kzg.FrPow.ARM64.exponentAt a.child.cpu = Crypto.Kzg.FrPow.ARM64.exponentAt b.child.cpu :=
    congrArg Crypto.Kzg.FrPow.ExponentWords.ofNat (a.exponent.trans b.exponent.symm)
  have same : Crypto.Kzg.FrPow.ARM64.PublicCall a.child.cpu b.child.cpu := by
    refine ⟨?_,?_,?_,?_,?_,ex⟩
    all_goals rw [a.childCPU,b.childCPU]
    · exact stack
    · exact input
    · rw [entered_exponent,entered_exponent,a.pc,b.pc]
    · rw [entered_result,entered_result,output]
    · exact link
  obtain ⟨events,count,left,right⟩ := Crypto.Kzg.FrPow.ARM64.paired _ _ same
  have pc : a.cpu.pc = b.cpu.pc := a.pc.trans b.pc.symm
  have prefixSame : prefixTrace a.cpu = prefixTrace b.cpu := by
    change ([⟨a.cpu.pc, a.cpu.pc + 4, a.cpu.sp, a.cpu.sp, []⟩,
      ⟨a.cpu.pc + 4, a.cpu.pc + 4 + 4, a.cpu.sp, a.cpu.sp, []⟩,
      ⟨a.cpu.pc + 4 + 4, (entered a.cpu).pc, a.cpu.sp, a.cpu.sp, []⟩] : List InstructionObservation) =
      [⟨b.cpu.pc, b.cpu.pc + 4, b.cpu.sp, b.cpu.sp, []⟩,
      ⟨b.cpu.pc + 4, b.cpu.pc + 4 + 4, b.cpu.sp, b.cpu.sp, []⟩,
      ⟨b.cpu.pc + 4 + 4, (entered b.cpu).pc, b.cpu.sp, b.cpu.sp, []⟩]
    rw [entered_pc, entered_pc, pc, stack]
  refine ⟨prefixTrace a.cpu ++ events,?_,(prefix_path a).append (lift_child left),?_⟩
  · have bound := Crypto.Kzg.FrPow.ARM64.count_bound (Crypto.Kzg.FrPow.ARM64.exponentAt a.child.cpu)
    simp only [List.length_append,count,prefixTrace,List.length_cons,List.length_nil,stepBound]
    omega
  · rw [prefixSame]
    exact (prefix_path b).append (lift_child right)

end Crypto.Kzg.FrInverse.Qualified.ARM64.Serial
