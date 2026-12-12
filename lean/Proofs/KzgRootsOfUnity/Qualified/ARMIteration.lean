import Proofs.KzgRootsOfUnity.Qualified.ARMLoopPath

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrMul.ARM64 (Operands)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open EthLib.Cryptography.Bls (Fr)

def calledProduct (s : State) := productEntry (afterCompare s)
def iterationResult (s : State) := afterIteration (multiply (calledProduct s))

private theorem compare_fields (s : State) :
    (afterCompare s).mem = s.mem ∧ (afterCompare s).sp = s.sp ∧
      (afterCompare s).status = s.status ∧ (afterCompare s).readReg64 .x19 = s.readReg64 .x19 ∧
      (afterCompare s).readReg64 .x20 = s.readReg64 .x20 ∧ (afterCompare s).readReg64 .x21 = s.readReg64 .x21 := by
  rw [compare_effect]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compare_address {base : Word} {s : State} {i order : Nat}
    (pc : s.pc = base + 0xb8#64) (input : s.readReg64 .x20 = BitVec.ofNat 64 order)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i) (within : i ≤ order) (size : order ≤ 2 ^ 32) :
    (afterCompare s).pc = base + (if i = order then 0xd8#64 else 0xc0#64) := by
  rw [compare_effect]
  change s.pc + (if (s.readReg64 .x20).toNat ≤ (s.readReg64 .x21).toNat then 32#64 else 8#64) = _
  rw [input, index, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : order < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), pc]
  by_cases done : i = order
  · rw [if_pos (by omega : order ≤ i), if_pos done, BitVec.add_assoc]
    rfl
  · rw [if_neg (by omega : ¬order ≤ i), if_neg done, BitVec.add_assoc]
    rfl

theorem product_registers (s : State) (i : Nat) (positive : 0 < i) (within : i ≤ 2 ^ 32)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i) :
    (calledProduct s).readReg64 .x2 = (element (s.readReg64 .x19) i).base ∧
    (calledProduct s).readReg64 .x0 = (element (s.readReg64 .x19) (i - 1)).base ∧
    (calledProduct s).readReg64 .x1 = s.sp + 32#64 ∧ (calledProduct s).mem = s.mem ∧
    (calledProduct s).sp = s.sp ∧ (calledProduct s).status = s.status := by
  obtain ⟨mem, stack, running, output, _, counter⟩ := compare_fields s
  obtain ⟨arg0, arg1, arg2, _, memory, sp, live⟩ := arguments_effect (afterCompare s)
  have called : calledProduct s =
      ((Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).writeReg64 .lr
        ((Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).pc + 4#64)).setPC
        ((Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).pc +
          BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyCall)) := by
    rw [calledProduct, productEntry, multiplyCall, Crypto.Poly1305.ARM64.call_state]
  rw [called]
  refine ⟨?_, ?_, ?_, memory.trans mem, sp.trans stack, live.trans running⟩
  · change (Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).readReg64 .x2 = _
    rw [arg0, output, counter, index, shift_position within]
    rfl
  · change (Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).readReg64 .x0 = _
    rw [arg1, output, counter, index, shift_position within]
    exact previous_address _ positive
  · change (Crypto.ARM64.Imported.runDecoded loopArguments (afterCompare s)).readReg64 .x1 = _
    rw [arg2, stack]

private theorem called_keeps {s : State} (r : BitVec 5) (lower : 19 ≤ r.toNat)
    (upper : r.toNat ≤ 21) : (calledProduct s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have allowed : nativeSaved r.toNat = true := by simp [nativeSaved]; omega
  have argsFrame : RegisterFrame nativeSaved (afterCompare s) (runDecoded loopArguments (afterCompare s)) := by
    apply decoded_register_frame
    decide +kernel
  rw [calledProduct, productEntry, multiplyCall, Crypto.Poly1305.ARM64.call_state]
  have avoids : r ≠ 30#5 := by intro impossible; rw [impossible] at upper; contradiction
  have noZero : r ≠ 31#5 := by intro impossible; rw [impossible] at upper; contradiction
  have result := argsFrame.regs r allowed
  simp only [State.readReg64, State.setPC, State.writeReg64, Reg.lr, RegFile.read, RegFile.write] at result ⊢
  simp (config := {decide := true}) [avoids, noZero, beq_iff_eq] at result ⊢
  have same : (afterCompare s).regs = s.regs := by rw [compare_effect]; rfl
  exact result.trans (congrArg (fun regs : RegFile => regs.regs r) same)

private theorem latch_fields (s : State) :
    (afterIteration s).mem = s.mem ∧ (afterIteration s).sp = s.sp ∧ (afterIteration s).status = s.status ∧
    (afterIteration s).readReg64 .x19 = s.readReg64 .x19 ∧
    (afterIteration s).readReg64 .x20 = s.readReg64 .x20 ∧
    (afterIteration s).readReg64 .x21 = s.readReg64 .x21 + 1#64 := by
  rw [after_iteration]
  simp [State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.setPC,
    RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]

structure IterationFacts (base : Word) (s t : State) (order i : Nat) : Prop where
  path : ∃ events, events.length = 227 ∧ LinkedExecution (imageAt base) s events t
  pc : t.pc = base + 0xb8#64
  sp : t.sp = s.sp
  live : t.status = .Running
  dest : t.readReg64 .x19 = s.readReg64 .x19
  orderReg : t.readReg64 .x20 = s.readReg64 .x20
  index : t.readReg64 .x21 = BitVec.ofNat 64 (i + 1)
  writtenPrefix : Prefix t.mem (s.readReg64 .x19) order (i + 1)
  frame : ∀ p, ¬(element (s.readReg64 .x19) i).Contains p → t.mem.cells p = s.mem.cells p
  nativeTrace : ∃ events, Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) (calledProduct s)
    Crypto.Kzg.FrMul.ARM64.code events (multiply (calledProduct s))
  returned : (multiply (calledProduct s)).pc = base + 0xd0#64
  returnStack : (multiply (calledProduct s)).sp = s.sp
  returnLive : (multiply (calledProduct s)).status = .Running

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem iteration {base : Word} {s : State} {order i : Nat} (pc : s.pc = base + 0xb8#64)
    (orderReg : s.readReg64 .x20 = BitVec.ofNat 64 order) (indexReg : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (positive : 0 < i) (index : i < order) (small : order ≤ 2 ^ 32)
    (live : s.status = .Running) (loaded : ∀ tag, tag = Code.roots ∨ tag = Code.multiply →
      (imageAt base tag).CodeLoaded s.mem)
    (extent : (outputRegion (s.readReg64 .x19) order).Valid)
    (before : Prefix s.mem (s.readReg64 .x19) order i)
    (rootValue : (readLimbs s.mem (s.sp + 32#64)).value = encodeValue (root order))
    (operands : Operands (calledProduct s)) :
    IterationFacts base s (iterationResult s) order i := by
  have roots := loaded .roots (.inl rfl)
  have multiplyCode := loaded .multiply (.inr rfl)
  have testPath := compare_path pc roots live
  have entered : (afterCompare s).pc = base + 0xc0#64 := by
    rw [compare_address pc orderReg indexReg index.le small, if_neg (by omega : i ≠ order)]
  have afterLive : (afterCompare s).status = .Running := (compare_fields s).2.2.1.trans live
  obtain ⟨argsPath, productPc, link⟩ :=
    product_entry entered (testPath.keeps_code roots) afterLive
  obtain ⟨out, previous, point, memory, stack, calledLive⟩ :=
    product_registers s i positive (index.le.trans small) indexReg
  have prevValue : (readLimbs (calledProduct s).mem ((calledProduct s).readReg64 .x0)).value =
      encodeValue (Fr.powNat (root order) (i - 1)) := by
    rw [previous, memory]
    exact before _ (by omega)
  have pointValue : (readLimbs (calledProduct s).mem ((calledProduct s).readReg64 .x1)).value =
      encodeValue (root order) := by rwa [point, memory]
  have product := product_effect (calledProduct s) (Fr.powNat (root order) (i - 1)) (root order)
    operands prevValue pointValue
  have traversed := testPath.append argsPath
  obtain ⟨body, replay⟩ :=
    product_replay productPc (traversed.keeps_code multiplyCode) (calledLive.trans live) product
  have bodyPath := replay_linked (routine := Code.multiply) replay
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have bodyCount := replay.event_count.trans Crypto.Kzg.FrMul.ARM64.verified_code.1
  have beforeLatch := traversed.append bodyPath
  have returnPc := product.returnPC.trans link
  have good := product.status.trans (calledLive.trans live)
  obtain ⟨tailPath, nextPc⟩ := latch_path returnPc (beforeLatch.keeps_code roots) good
  obtain ⟨resultMem, localSp, localLive, dest, sizeReg, counter⟩ := latch_fields (multiply (calledProduct s))
  have memStable : (iterationResult s).mem = (multiply (calledProduct s)).mem := resultMem
  have resultSp := localSp.trans (product.stack.trans stack)
  have resultLive := localLive.trans good
  have productReg (r : BitVec 5) (lower : 19 ≤ r.toNat) (upper : r.toNat ≤ 21) :
      (multiply (calledProduct s)).readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (product.abi.regs r (by simp [nativeSaved]; omega)).trans (called_keeps r lower upper)
  have resultIndex : (iterationResult s).readReg64 .x21 = BitVec.ofNat 64 (i + 1) := by
    rw [iterationResult, counter, productReg 21#5 (by decide) (by decide), indexReg, BitVec.ofNat_add]
  have wrote : (readLimbs (iterationResult s).mem (element (s.readReg64 .x19) i).base).value =
      encodeValue (Fr.powNat (root order) i) := by
    rw [memStable, ← out, ← next_power order i positive]
    exact product.value
  have unchanged (p : Word) (outside : ¬(element (s.readReg64 .x19) i).Contains p) :
      (iterationResult s).mem.cells p = s.mem.cells p := by
    have regArea : (⟨(calledProduct s).readReg64 .x2, 32⟩ : Region) = element (s.readReg64 .x19) i := by
      change (⟨(calledProduct s).readReg64 .x2, 32⟩ : Region) = ⟨(element (s.readReg64 .x19) i).base, 32⟩
      rw [out]
    rw [memStable]
    have afterMul := product.outside (by rw [regArea]; exact element_valid extent index)
      p (by rwa [regArea])
    rw [afterMul, memory]
  have argsCount : (productCallTrace (afterCompare s)).length = 4 := by
    simp only [productCallTrace, List.length_append, List.length_singleton, decodedEvents_length]
    rfl
  exact ⟨⟨_, by simp [argsCount, bodyCount], beforeLatch.append tailPath⟩,
    nextPc, resultSp, resultLive, dest.trans (productReg 19#5 (by decide) (by decide)),
    sizeReg.trans (productReg 20#5 (by decide) (by decide)), resultIndex, prefix_step extent index before wrote (fun p _ => unchanged p), unchanged,
    ⟨body, replay⟩, returnPc, product.stack.trans stack, good⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
