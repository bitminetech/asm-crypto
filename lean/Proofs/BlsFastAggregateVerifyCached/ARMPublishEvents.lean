import Proofs.BlsFastAggregateVerifyCached.ARMPublishReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.ARM64 (copyPair pairSource pairTarget copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsKeyCacheFill (Request)
open Crypto.Baseline (Address)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses DataAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

variable {s : State} {base : Address} {r : Request} {i : Nat} {f : Stack}

def straight (pc sp : Word) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | a :: rest => ⟨pc,pc+4#64,sp,sp,a⟩ :: straight (pc+4#64) sp rest

def two (pc sp target : Word) (data : List DataAccess := []) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,data⟩,⟨pc+4#64,target,sp,sp,[]⟩]

def pairEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩]

theorem pair_events (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    decodedEvents copyPair s = pairEvents s.pc s.sp (pairSource s) (pairTarget s) := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair,pairEvents,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes, pairSource, pairTarget, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]


open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.Poly1305.ARM64 (run_append)

def copyEvents (pc sp src dst : Word) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => copyEvents pc sp src dst n ++
      pairEvents (pc+BitVec.ofNat 64 (8*n)) sp (src+BitVec.ofNat 64 (16*n)) (dst+BitVec.ofNat 64 (16*n))

theorem copy_events {size : Nat} (s : Arm64.State)
    (d : (copiedRegion (pairTarget s) size).Valid) (r : (copiedRegion (pairSource s) size).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) size).Disjoint (copiedRegion (pairSource s) size))
    (readable : ∀ i : Fin size, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin size, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : 2 * n ≤ size) :
    decodedEvents (List.replicate n copyPair).flatten s = copyEvents s.pc s.sp (pairSource s) (pairTarget s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := copy_prefix s d r shares readable writable n (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < size := by omega
    have fitHigh : 2 * n + 1 < size := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    rw [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      decodedEvents_append,ih (by omega),pair_events mid rl rh wl wh,old.pc,old.stack,old.source,old.target]
    rfl

def pointEvents (pc sp src dst : Word) :=
  straight pc sp [[],[]] ++ copyEvents (pc+8#64) sp src dst 6

theorem point_events (s : State) (b : Buffers (s.readReg64 .x28+56#64) (s.sp + 144#64) 12)
    (a : CopyAccess s.mem (s.readReg64 .x28+56#64) (s.sp + 144#64) 12) :
    decodedEvents pointMove s = pointEvents s.pc s.sp (s.sp + 144#64) (s.readReg64 .x28+56#64) := by
  have head : decodedEvents pointHead s = straight s.pc s.sp [[],[]] := by rfl
  rw [pointMove,decodedEvents_append,head]
  let u := runDecoded pointHead s
  obtain ⟨h,m,pc,source,target⟩ := point_head s
  have z : Buffers (pairTarget u) (pairSource u) 12 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 12 := by rw [target,source,m]; exact a
  rw [copy_events u z.target z.source (.inr z.apart) w.read w.write 6 (by decide),pc,h.stack,source,target]
  rfl

def keyEvents (pc sp src dst : Word) :=
  straight pc sp [[],[]] ++ copyEvents (pc+8#64) sp src dst 3

theorem key_events (s : State) (b : Buffers (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6)
    (a : CopyAccess s.mem (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6) :
    decodedEvents keyMove s = keyEvents s.pc s.sp (s.readReg64 .x27) (s.readReg64 .x28+8#64) := by
  have head : decodedEvents keyHead s = straight s.pc s.sp [[],[]] := by rfl
  rw [keyMove,decodedEvents_append,head]
  let u := runDecoded keyHead s
  obtain ⟨h,m,pc,source,target⟩ := key_head s
  have z : Buffers (pairTarget u) (pairSource u) 6 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 6 := by rw [target,source,m]; exact a
  rw [copy_events u z.target z.source (.inr z.apart) w.read w.write 3 (by decide),pc,h.stack,source,target]
  rfl

theorem tag_write_events (s : State) (write : s.mem.canWrite (s.readReg64 .x28) 8 = true) :
    decodedEvents storeStatus s = straight s.pc s.sp [[⟨true,s.readReg64 .x28,8⟩]] := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at write
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,straight,MemWidth.bytes,
    storeStatus,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    State.readReg64,RegFile.read,State.advancePC,State.setMem,write]

theorem branch_events (s : State) :
    decodedEvents branch s = two s.pc s.sp (runDecoded branch s).pc := by
  unfold branch
  simp (config := {decide := true}) [two,decodedEvents,instructionObservation,runDecoded,dataAccesses,
    execInstWithSvc,execMoveWide,State.advancePC,State.setPC]
  split <;> rfl

def pointWrite (pc sp dst : Word) :=
  pointEvents pc sp (sp + 144#64) (dst+56#64) ++ straight (pc+56#64) sp [[]]

theorem point_write_events (s : State)
    (b : Buffers (s.readReg64 .x28+56#64) (s.sp + 144#64) 12)
    (a : CopyAccess s.mem (s.readReg64 .x28+56#64) (s.sp + 144#64) 12) :
    decodedEvents copyPoint s = pointWrite s.pc s.sp (s.readReg64 .x28) := by
  have bytes : copyPoint = pointMove ++ setValid := rfl
  obtain ⟨h,_,p⟩ := point_move s b a
  have set (t : State) : decodedEvents setValid t = straight t.pc t.sp [[]] := by rfl
  rw [bytes,decodedEvents_append,point_events s b a,set,h.stack,p]
  rfl

def keyWrite (pc sp dst src : Word) :=
  straight pc sp [[⟨true,dst,8⟩]] ++ keyEvents (pc+4#64) sp src (dst+8#64)

theorem key_write_events (s : State) (write : s.mem.canWrite (s.readReg64 .x28) 8 = true)
    (b : Buffers (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6)
    (a : CopyAccess (s.mem.write64 (s.readReg64 .x28) (s.readReg64 .x9))
      (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6) :
    decodedEvents storeEntry s = keyWrite s.pc s.sp (s.readReg64 .x28) (s.readReg64 .x27) := by
  have bytes : storeEntry = storeStatus ++ keyMove := rfl
  obtain ⟨h,m,p⟩ := store_status s write
  rw [bytes,decodedEvents_append,tag_write_events s write,key_events _ (by rw [h.entry,h.key];exact b)
    (by rw [h.entry,h.key,m];exact a),p,h.stack,h.entry,h.key]
  rfl

#print axioms pair_events
#print axioms copy_events
#print axioms point_events
#print axioms key_events
#print axioms tag_write_events
#print axioms branch_events
#print axioms point_write_events
#print axioms key_write_events

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
