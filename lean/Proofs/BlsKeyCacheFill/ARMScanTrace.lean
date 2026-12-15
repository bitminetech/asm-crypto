import Proofs.BlsKeyCacheFill.ARMEvents

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}


open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Imported (InstructionObservation)
set_option maxHeartbeats 3300000

def compareEvents (pc sp dst src target : Word) :=
  straight pc sp [[],[],[]] ++ pairReads (pc+12#64) sp (dst+8#64) src ++
  pairReads (pc+36#64) sp (dst+24#64) (src+16#64) ++
  pairReads (pc+60#64) sp (dst+40#64) (src+32#64) ++ two (pc+84#64) sp target

theorem compare_events (s : State) (a : HasKey s.mem (s.readReg64 .x24+8#64)) (b : HasKey s.mem (s.readReg64 .x23)) :
    decodedEvents compareKey s = compareEvents s.pc s.sp (s.readReg64 .x24) (s.readReg64 .x23) (checkedKey s).pc := by
  have splitCode : compareKey = comparison ++ compareEnd := compare_bytes
  have z := compare_all s a b
  rw [checkedKey,splitCode,decodedEvents_append,run_append,compare_end_events,z.pc,z.stack]
  simp only [comparison,decodedEvents_append,run_append,compare_start_events]
  have h0 := compare_initial s
  have h1 := h0.stepPair
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have h2 := h1.stepPair
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have e0 := h0.events
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have e1 := h1.events
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have e2 := h2.events
    (by simpa [BitVec.add_assoc] using a 4 (by decide))
    (by simpa [BitVec.add_assoc] using a 5 (by decide))
    (by simpa [BitVec.add_assoc] using b 4 (by decide))
    (by simpa [BitVec.add_assoc] using b 5 (by decide))
  rw [e2,e1,e0]
  simp [compareEvents,BitVec.add_assoc]

def scanEvents (pc sp cache dst src tag target : Word) :=
  two pc sp (pc+8#64) ++
  (straight (pc+8#64) sp [[⟨false,cache+8#64,8⟩],[],[⟨false,cache+16#64,8⟩],[],[],[]] ++
    two (pc+32#64) sp (pc+32#64 + if tag = 0#64 then 100#64 else 8#64) [⟨false,dst,8⟩]) ++
    if tag = 0#64 then [] else compareEvents (pc+32#64+8#64) sp dst src target

theorem scan_events (a : Registers r i s) (v : r.Valid) (hi : r.active i)
    (read : Request.read s.mem r.args = r) (access : ReadAt s r i) :
    scanTrace s = scanEvents s.pc s.sp r.args.cache (r.slot i).base (r.input i).base
      (s.mem.read64 (r.slot i).base) (scan s).pc := by
  obtain ⟨z,m,p,sp,_⟩ := addressed_effect a v (lt_trans hi.2 v.stop_small) hi.2 read access.stride access.offset
  obtain ⟨h,w,pc⟩ := test_effect a v (lt_trans hi.2 v.stop_small)
  have y := a.keep h
  rw [if_pos hi.2] at pc
  have rr : (addressed s).mem.canRead ((addressed s).readReg64 .x24) 8 = true := by rw [z.entry,m];exact access.status
  have tt : tag (addressed s) = s.mem.read64 (r.slot i).base := by rw [tag,z.entry,m]
  obtain ⟨k,n,gate⟩ := tagged_effect (addressed s) rr
  have x := z.keep k
  have gateEq := tag_events _ rr
  rw [gate,p,sp,z.entry] at gateEq
  rw [scanTrace,locate_bytes,decodedEvents_append,end_events,pc,address_events (tested s)
    (by rw [w,y.cache];exact access.stride) (by rw [w,y.cache];exact access.offset),y.cache,h.stack,pc]
  rw [show runDecoded addresses (tested s) = addressed s from rfl,gateEq,scanEvents,←tt]
  by_cases empty : tag (addressed s) = 0#64
  · rw [if_pos empty,if_pos empty,if_pos empty]
  · rw [if_neg empty,if_neg empty,if_neg empty,scan,probe,if_neg empty,
      compare_events _ (by rw [x.entry,n,m];exact access.stored) (by rw [x.key,n,m];exact access.input),
      gate,if_neg empty,p,k.stack,sp,x.entry,x.key]

theorem scan_bound (s : State) : (scanTrace s).length ≤ 33 := by
  have count (ops : List Arm64.Instr) (t : State) : (decodedEvents ops t).length = ops.length := by
    induction ops generalizing t with
    | nil => rfl
    | cons _ _ ih => simp only [decodedEvents,List.length_cons,ih]
  unfold scanTrace
  split <;> simp only [List.length_append,List.length_nil,count] <;> decide +kernel

end Crypto.BlsKeyCacheFill.ARM64
