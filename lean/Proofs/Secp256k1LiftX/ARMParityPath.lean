import Proofs.Secp256k1LiftX.ARMParity

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Linked (PureOperation)
open Crypto.ARM64.Imported (instructionObservation loaded_fetch_of_fetch address_delta)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned readable_block)

def parityTrace (u : State) :=
  decodedEvents parityRead u ++ [instructionObservation parityJump (runDecoded parityRead u)]

private theorem probe (s : State) (align : (s.sp &&& 15#64) = 0)
    (read : s.mem.canRead (s.sp + 96#64) 8 = true) :
    (runDecoded parityRead s).pc = s.pc + 8#64 ∧ (runDecoded parityRead s).status = s.status ∧
    (runDecoded parityRead s).sp = s.sp := by
  open Arm64 in
    simp [parityRead,parityCode,runDecoded,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,
      checkRegSPAligned,AddrMode.baseReg,Memory.readSized,State.spAligned,State.writeReg64,State.advancePC,
      align,read,State.writeReg,State.readReg,evalLogical,shiftVal,shift64,Reg.x9,BitVec.add_assoc]

theorem Invocation.probe_ready {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u) (regs : Registers base s u) :
    (u.sp &&& 15#64) = 0 ∧ u.mem.canRead (u.sp + 96#64) 8 = true := by
  rw [regs.stack]
  have rd := retains_readable path _ (c.read_slot .temporary)
  have reads := readable_block _ _ 0 rd.valid rd.read (by change 0 + 32 ≤ 32; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at reads
  refine ⟨?_,reads.first⟩
  rw [locals_base]
  exact mask_aligned _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 288 c.stackAlignment (by decide)
    (by have := c.stackAvailable; omega))

def matchesTag (s : State) := matching (UInt8.ofBitVec (keyTag s)) (yOrdinary (keyX s))

theorem Engine.keep_eq {base : BitVec 64} {s u : State} (e : Engine base s u (throughParity (keyX s))) :
    keep u = matchesTag s := by
  have temp := (e.holds .temporary (yOrdinary (keyX s)) rfl).1
  unfold matchesTag
  rw [← temp,← sameParity_word,keep,e.regs.stack,e.regs.tag]
  rfl


theorem Invocation.parity_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u)
    (e : Engine base s u (throughParity (keyX s)))
    (site : u.pc = base + 372#64) :
    let v := runDecoded parityCode u
    LinkedExecution (imageAt base) u (parityTrace u) v ∧ Engine base s v (throughParity (keyX s)) ∧
      v.pc = base + (if matchesTag s then 416#64 else 384#64) := by
  obtain ⟨align,read⟩ := c.probe_ready path e.regs
  have done := parity_result u align read
  have live := done.live.trans e.regs.live
  obtain ⟨pc,status,_⟩ := probe u align read
  have first := c.block path parity_checked.1 site (status.trans e.regs.live)
  let v := runDecoded parityRead u
  have relative : (v.pc - base).toNat = 380 := by
    rw [pc,site,BitVec.add_assoc,show 372#64 + 8#64 = 380#64 by decide,address_delta]
    rfl
  have fetched : (wrapperImage base).fetch v.pc = some parityJump := by
    change ((wrapperImage base).readWordOff (v.pc - base).toNat).bind Arm64.decode = _
    rw [relative]; exact parity_checked.2
  have loaded := first.keeps_code (path.keeps_code (c.loaded .wrapper))
  have next : LinkedExecution (imageAt base) v [instructionObservation parityJump v] (runDecoded parityCode u) := by
    exact LinkedExecution.step (routine := Image.wrapper) (.pure (PureOperation.testBit .W32 false .x9 0 36#64))
      (status.trans e.regs.live) fetched (loaded_fetch_of_fetch loaded fetched) (.nil _ live)
  refine ⟨first.append next,?_,?_⟩
  · exact ⟨⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,done.output.trans e.regs.output,
      done.pool.trans e.regs.pool,done.tag.trans e.regs.tag,live⟩,
      by rw [done.memory]; exact e.frame,by rw [done.memory]; exact e.holds⟩
  · rw [done.pc,site,e.keep_eq,BitVec.add_assoc]
    split <;> rfl

end Crypto.Secp256k1.LiftX.ARM64
