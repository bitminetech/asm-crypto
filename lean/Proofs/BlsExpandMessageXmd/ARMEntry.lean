import Proofs.BlsExpandMessageXmd.ARMReject
import Proofs.BlsExpandMessageXmd.ARMPublic

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.BlsXmd.ARM64 (Stack Saved)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents enteredState read64_eq_of_cells writeWords_canRead)

def start (s : State) := enteredState s 96

def clear (s : State) (a : Word) : Prop :=
  ∀ i : Fin 8, 96 ≤ (a + BitVec.ofNat 64 i.val - (s.sp-96#64)).toNat

structure Headers (s : State) : Prop extends Readable s where
  away0 : clear s (s.readReg64 .x0 + 16#64)
  away1 : clear s (s.readReg64 .x1 + 16#64)
  away2 : clear s (s.readReg64 .x2)
  away3 : clear s (s.readReg64 .x3)
  away4 : clear s (s.readReg64 .x4)

variable {s t : State} {base : Word}

theorem start_word (a : Word) (h : clear s a) :
    (start s).mem.read64 a = s.mem.read64 a :=
  read64_eq_of_cells a (fun i => Stack.outside s _ (h i))

theorem start_right (a : Word) (h : s.mem.canRead a 8 = true) :
    (start s).mem.canRead a 8 = true :=
  writeWords_canRead s.mem (s.sp-96#64)
    (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 a 8 h

theorem Headers.readable (h : Headers s) : Readable (start s) :=
  ⟨start_right _ h.length,start_right _ h.msg,start_right _ h.dst,start_right _ h.work,start_right _ h.output⟩

theorem Headers.route_eq (h : Headers s) : route (start s) = route s := by
  have a : msg (start s) = msg s := start_word _ h.away0
  have b : dst (start s) = dst s := start_word _ h.away1
  have c : len (start s) = len s := start_word _ h.away2
  have d : work (start s) = work s := start_word _ h.away3
  have e : outSize (start s) = outSize s := start_word _ h.away4
  rw [route,route,a,b,c,d,e]

theorem Public.start_eq (same : Public s t) (left : Headers s) (right : Headers t) :
    Public (start s) (start t) :=
  ⟨congrArg (· + 28#64) same.pc,congrArg (· - 96#64) same.sp,
   same.p0,same.p1,same.p2,same.p3,same.p4,
   (start_word _ left.away0).trans (same.msgEq.trans (start_word _ right.away0).symm),
   (start_word _ left.away1).trans (same.dstEq.trans (start_word _ right.away1).symm),
   (start_word _ left.away2).trans (same.lenEq.trans (start_word _ right.away2).symm),
   (start_word _ left.away3).trans (same.workEq.trans (start_word _ right.away3).symm),
   (start_word _ left.away4).trans (same.outputEq.trans (start_word _ right.away4).symm)⟩

structure Front (base : Word) (s : State) : Prop where
  stack : Stack s
  headers : Headers s
  loaded : (programAt outer base).CodeLoaded s.mem
  pc : s.pc = base
  live : s.status = .Running

theorem Front.enter (h : Front base s) :
    Replay (programAt outer base) s (saveCode 96) (frameEnterEvents s.pc s.sp 96) (start s) :=
  h.stack.enter fragments.1 h.pc h.loaded h.live

theorem Front.loaded_start (h : Front base s) :
    (programAt outer base).CodeLoaded (start s).mem :=
  h.enter.keeps_code (checkStraightLine_permitted fragments.1) h.loaded

theorem Front.gates (h : Front base s) : GateRun base (start s) (route s) := by
  rw [← h.headers.route_eq]
  apply gate_run (start s) h.headers.readable h.loaded_start h.live
  change s.pc + 28#64 = _
  rw [h.pc];rfl

def before (s : State) := lastState (start s) (route s)
def events (s : State) := frameEnterEvents s.pc s.sp 96 ++ gateEvents (start s) (route s)

theorem Front.entry_replay (h : Front base s) :
    Replay (programAt outer base) s (saveCode 96 ++ gateCode (route s)) (events s) (before s) :=
  h.enter.append h.gates.replay

theorem Front.saved (h : Front base s) : Saved s (before s) :=
  h.stack.saved.keep (gate_stable (start s) (route s)).sp (gate_stable (start s) (route s)).mem

theorem Front.public_events (h : Front base s) (k : Front base t) (same : Public s t) :
    events s = events t := by
  have gates := (same.start_eq h.headers k.headers).trace h.headers.readable k.headers.readable
  rw [h.headers.route_eq,k.headers.route_eq] at gates
  rw [events,events,gates,same.pc,same.sp]

theorem Front.failure (h : Front base s) (fail : route s ≠ .expand) :
    ∃ out, Replay (programAt outer base) s
      (saveCode 96 ++ (gateCode (route s) ++ report (route s) :: restoreCode 96))
      (events s ++ rejectEvents (before s) (s.readReg64 .lr)) out ∧
      Returned s (start s) out (status (msg s).toNat (dst s).toNat (len s).toNat
        (work s).toNat (outSize s).toNat) := by
  obtain ⟨out,run,ret⟩ := reject_exact h.gates fail h.stack.saved h.loaded_start
  rw [route_code] at ret
  refine ⟨out,?_,ret⟩
  rw [events,List.append_assoc]
  exact h.enter.append run

theorem Front.success (h : Front base s) (ok : route s = .expand) :
    (before s).pc = addr base 96 ∧ Stable (start s) (before s) ∧ Saved s (before s) ∧
    (len s).toNat ≤ maxLength ∧ workspace (msg s).toNat (dst s).toNat ≤ (work s).toNat ∧
    24 + (len s).toNat ≤ (outSize s).toNat := by
  obtain ⟨limit,space,fits⟩ := (route_success s).mp ok
  obtain ⟨minSize,reserved⟩ := workspace_required (msg s).toNat (dst s).toNat
  exact ⟨h.gates.pc.trans (by rw [ok];rfl),gate_stable _ _,h.saved,limit,
    minSize.trans (reserved.trans space),fits⟩

#print axioms start_word
#print axioms start_right
#print axioms Headers.readable
#print axioms Headers.route_eq
#print axioms Public.start_eq
#print axioms Front.enter
#print axioms Front.loaded_start
#print axioms Front.gates
#print axioms Front.entry_replay
#print axioms Front.saved
#print axioms Front.public_events
#print axioms Front.failure
#print axioms Front.success

end Crypto.BlsExpandMessageXmd.ARM64
