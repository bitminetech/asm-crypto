import Proofs.KzgBatchInverse.ARMSeed

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t : State}
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append writeWords_canRead writeWords)
open Crypto.Kzg.FrInverse.ARM64 (copyAt copyTwo copy_two_words)
open Crypto.Poly1305.ARM64 (run_append)

theorem literal_events (s : State) (r : ReadBlock s.mem (s.readReg64 .x11))
    (w : WriteBlock s.mem (s.readReg64 .x12)) :
    decodedEvents (copyAt 0 ++ copyAt 16) s =
      blockEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) true := by
  have a := r.first
  have b := r.second
  have c : (copyTwo s.mem (s.readReg64 .x11) (s.readReg64 .x12)).canRead
      (s.readReg64 .x11+16#64) 8 = true := by
    rw [copy_two_words];exact writeWords_canRead _ _ _ _ _ _ r.third
  have d : (copyTwo s.mem (s.readReg64 .x11) (s.readReg64 .x12)).canRead
      (s.readReg64 .x11+24#64) 8 = true := by
    rw [copy_two_words];exact writeWords_canRead _ _ _ _ _ _ r.fourth
  obtain ⟨e,f,g,h⟩ := w
  simp (config := {decide := true}) [State.readReg64,RegFile.read,copyTwo] at a b c d e f g h
  simp (config := {decide := true}) [copyAt,decodedEvents,blockEvents,instructionObservation,dataAccesses,
    MemWidth.bytes,execInstWithSvc,execLdp,execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
    evalAddrMode,Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    BitVec.add_assoc,a,b,c,d,e,f,g,h]

theorem select_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents selectOne s = decodedEvents selectOne t := by
  simp (config := {decide := true}) [setup_bytes.2.1,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

theorem clear_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents clear s = decodedEvents clear t := by
  simp (config := {decide := true}) [setup_bytes.2.2.1,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,State.setPC,pc,sp]

theorem Ready.seedEvents (h : Ready c s) (b : Begun c s) :
    decodedEvents setup s = decodedEvents selectOne s ++
      blockEvents (c.base + 56#64) s.sp (oneAddress c.base) s.sp true ++
      decodedEvents clear (runDecoded (selectOne ++ (copyAt 0 ++ copyAt 16)) s) := by
  have p := selection c.base s b.pc
  rw [setup_bytes.2.2.2,decodedEvents_append,decodedEvents_append,literal_events _
    (by rw [p.memory,p.one];exact h.unitReadable) (by rw [p.memory,p.out];exact h.initialWrite b),
    p.pc,p.stack,p.one,p.out]

theorem Ready.lastClear (h : Ready c s) (b : Begun c s) :
    let t := runDecoded (selectOne ++ (copyAt 0 ++ copyAt 16)) s
    t.pc = c.base + 72#64 ∧ t.sp = c.frame.low := by
  have p := selection c.base s b.pc
  have q := copied_effect (runDecoded selectOne s) (by rw [p.one];exact h.oneValid)
    (by rw [p.out,b.stack];exact h.layout.product.valid) (by rw [p.one,p.out,b.stack];exact h.oneApart)
    (by rw [p.memory,p.one];exact h.unitReadable) (by rw [p.memory,p.out];exact h.initialWrite b)
  rw [run_append]
  exact ⟨by rw [q.pc,p.pc,BitVec.add_assoc];rfl,q.stack.trans (p.stack.trans b.stack)⟩

theorem seed_public (same : Public c d) (h : Ready c s) (g : Ready d t)
    (a : Begun c s) (b : Begun d t) :
    decodedEvents setup s = decodedEvents setup t ∧ (decodedEvents setup s).length ≤ 12 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,same.base]
  have sp : s.sp = t.sp := by rw [a.stack,b.stack,same.stack]
  have u := h.lastClear a
  have v := g.lastClear b
  have last := clear_public (u.1.trans ((congrArg (· + 72#64) same.base).trans v.1.symm))
    (u.2.trans ((congrArg Stack.low same.stack).trans v.2.symm))
  constructor
  · rw [h.seedEvents a,g.seedEvents b,last,select_public pc sp,same.base,sp]
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide

end Crypto.Kzg.BatchInverse.ARM64
