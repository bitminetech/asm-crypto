import Proofs.BlsKeyCacheFill.ARMLaunch

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.ARM64 (frameMem)

def savedMemory (s : State) := frameMem s 96#64

theorem saved_frame (s : State) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea s.mem (frameMem s 96#64) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  exact writeWords_outside _ _ _ 12 p delta

theorem saved_outside (s : State) (room : (layoutAt s).Good) :
    Outside (layoutAt s).area s.mem (savedMemory s) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  exact fun p hp => saved_frame s room p (fun h => hp (room.inside _ _ fits p h))

theorem saved_request (s : State) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) : Request.read (savedMemory s) (args s) = request s :=
  v.read_eq (fun p hp => saved_outside s room p (apart.2 p (.inl hp)))

def reserved (s : State) := runDecoded initial s
def loaded (s : State) := runDecoded loadBounds (reserved s)
def started (s : State) := runDecoded (boundsCode (loaded s)) (loaded s)

structure Started (s t : State) : Prop where
  pc : t.pc = s.pc+72#64
  stack : t.sp = (layoutAt s).low
  memory : t.mem = savedMemory s
  regs : Registers (request s) (request s).first t
  live : t.status = s.status

theorem start_effect (s : State) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area)
    (init : Initialized s (reserved s)) (input : Loaded (reserved s) (loaded s)) :
    Started s (started s) := by
  have eq := saved_request s room v apart
  have count := request_stop (savedMemory s) (args s)
  rw [eq] at count
  have first : (savedMemory s).read64 (args s).firstPtr = BitVec.ofNat 64 (request s).first := by
    rw [← eq]
    simp [Request.read]
  have h := bounds_effect (loaded s)
  refine ⟨?_,h.stack.trans (input.stack.trans init.stack),h.mem.trans (input.mem.trans init.memory),
    ⟨h.keys.trans (input.keys.trans init.source),?_,?_,h.cache.trans (input.cache.trans init.dest)⟩,
      h.live.trans (input.live.trans init.live)⟩
  · rw [started,h.pc,input.pc,init.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [started,h.first,input.first,init.memory,init.firstPtr]
    exact first
  · rw [started,h.bound,input.first,input.count,input.capacity,init.firstPtr,init.countPtr,init.dest,init.memory]
    exact count

theorem Started.cursor (h : Started s t) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) :
    Cursor (request s) s.mem t.mem (request s).first := by
  rw [h.memory]
  exact begin_cursor v apart (saved_outside s room)

end Crypto.BlsKeyCacheFill.ARM64
