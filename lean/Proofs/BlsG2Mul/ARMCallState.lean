import Proofs.BlsG2Mul.ARMDoubleResources

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsG2MulProfileImage

theorem Child.saved (c : Child) (s : State) :
    (c.entered s).readReg64 .x19 = s.readReg64 .x19 ∧
    (c.entered s).readReg64 .x20 = s.readReg64 .x20 ∧
    (c.entered s).readReg64 .x21 = s.readReg64 .x21 ∧
    (c.entered s).readReg64 .x22 = s.readReg64 .x22 := by
  cases c <;> simp (config := {decide := true}) [Child.entered, Child.args, Child.jump, Child.target,
    Child.callOffset, arm64DoubleDelta, arm64AddDelta, runDecoded, execInstWithSvc, execAddSubImm,
    evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setPC, RegFile.read, RegFile.write, addWithCarry64_add]

#print axioms Child.saved
theorem Child.events_public (c : Child) {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) : c.events s = c.events t := by
  cases c <;> simp (config := {decide := true}) [Child.events, Child.args, Child.jump, Child.target,
    Child.callOffset, Crypto.BlsG2MulProfileImage.arm64DoubleDelta, Crypto.BlsG2MulProfileImage.arm64AddDelta,
    Crypto.HMACSHA256.ARM64.decodedEvents, Crypto.ARM64.Imported.instructionObservation,
    Crypto.ARM64.Imported.dataAccesses, Crypto.ARM64.Imported.runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, pc, stack,
    Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

#print axioms Child.events_public

open Crypto.Poly1305 (Word)
open Crypto.BlsG2Add.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsG2Double (pointRegion)
open EthLib.Cryptography.Bls (G2 G1)

abbrev Platform := RegisterFrame keepPlatform

theorem Child.platform (k : Child) (s : State) : Platform s (k.entered s) := by
  have frame := decoded_register_frame keepPlatform k.args s (by cases k <;> decide +kernel)
  apply frame.trans
  let t := runDecoded k.args s
  change Platform t (Crypto.ChaCha20.ARM64.execute (.bl _) t)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro r test
  have h : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp test)
  subst r
  rfl

structure Active {base : Word} (c : Invocation base) (s : State) extends Current c s where
  sp : s.sp = work c.cpu
  res : s.readReg64 .x19 = output c.cpu
  src : s.readReg64 .x20 = point c.cpu
  key : s.readReg64 .x22 = scalar c.cpu
  live : s.status = .Running
  slots : ∀ p, (saved c.cpu).Contains p → s.mem.cells p =
    (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p

variable {base : Word} {c : Invocation base} {s t : State}

theorem Active.enter (h : Active c s) (k : Child)
    (pc : s.pc = base + BitVec.ofNat 64 k.argumentOffset) :
    LinkedExecution base s (k.events s) (k.entered s) ∧ Nested c (k.entered s) := by
  have a := k.prepared pc
  have run := k.replay pc (h.images .wrapper) h.live
  refine ⟨run,h.toCurrent.advance run (fun p _ => by rw [a.memory]),a.stack.trans h.sp,?_,a.live.trans h.live⟩
  rw [a.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero c.alignedBase))]
  cases k <;> decide

structure Called (c : Invocation base) (k : Child) (dst : Slot) (s t : State) : Prop where
  active : Active c t
  pc : t.pc = base+BitVec.ofNat 64 (k.callOffset+4)
  counter : t.readReg64 .x21 = s.readReg64 .x21
  platform : Platform s t
  exterior : ∀ p, ¬(childStack c.cpu).Contains p → ¬(dst.region c.cpu).Contains p →
    t.mem.cells p = s.mem.cells p

theorem Active.resume (h : Active c s) {k : Child} (dst : Slot)
    (prep : Prepared k base s (k.entered s)) (resumed : Resumed (k.entered s) t)
    {ev : List InstructionObservation} (path : LinkedExecution base s ev t)
    (frame : ∀ p, ¬(childStack c.cpu).Contains p → ¬(dst.region c.cpu).Contains p →
      t.mem.cells p = (k.entered s).mem.cells p) : Called c k dst s t := by
  have exterior (p : Word) (a : ¬(childStack c.cpu).Contains p) (b : ¬(dst.region c.cpu).Contains p) :
      t.mem.cells p = s.mem.cells p := (frame p a b).trans (by rw [prep.memory])
  have stable := h.toCurrent.advance path (fun p ha =>
    exterior p (fun hit => ha (.inr (c.childStack_inside p hit))) (fun hit => ha (c.slot_exclusive dst p hit)))
  obtain ⟨out,src,index,key⟩ := k.saved s
  exact ⟨⟨stable,resumed.stack.trans (prep.stack.trans h.sp),resumed.result.trans (out.trans h.res),
    resumed.point.trans (src.trans h.src),resumed.scalar.trans (key.trans h.key),resumed.live,
    fun p hit => (exterior p (fun u => c.childStack_saved p ⟨u,hit⟩)
      (fun u => c.slot_saved dst p ⟨u,hit⟩)).trans (h.slots p hit)⟩,
    resumed.returned.trans prep.link,resumed.index.trans index,(k.platform s).trans resumed.platform,exterior⟩

#print axioms Active.enter
#print axioms Active.resume
end Crypto.BlsG2Mul.ARM64
