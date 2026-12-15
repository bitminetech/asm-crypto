import Proofs.BlsKeyCacheFill.X86Launch

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def savedMemory (s : Cpu) := byteView (pushedMemory s 6)

theorem saved_frame (s : Cpu) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea (byteView s.mem) (byteView (pushedMemory s 6)) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  have eq := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem saved_outside (s : Cpu) (room : (layoutAt s).Good) :
    Outside (layoutAt s).area (byteView s.mem) (savedMemory s) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  exact fun p hp => saved_frame s room p (fun h => hp (room.inside _ _ fits p h))

theorem saved_request (s : Cpu) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) : Request.read (savedMemory s) (args s) = request s :=
  v.read_eq (fun p hp => saved_outside s room p (apart.2 p (.inl hp)))

def reserved (s : Cpu) := execute initial s
def started (s : Cpu) := execute (boundsCode (reserved s)) (reserved s)

structure Started (s t : Cpu) : Prop where
  pc : t.rip = s.rip+47#64
  stack : t.regs.get .rsp = (layoutAt s).low
  memory : (byteView t.mem) = savedMemory s
  regs : Registers (request s) (request s).first t
  live : t.ms = s.ms

theorem start_effect (s : Cpu) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area)
    (live : s.ms = none) (clip : canonical (s.rip+44#64) = true)
    (loop : canonical (s.rip+47#64) = true) :
    Started s (started s) := by
  have eq := saved_request s room v apart
  have count := request_stop (savedMemory s) (args s)
  rw [eq] at count
  have first : (savedMemory s).read64 (args s).firstPtr = BitVec.ofNat 64 (request s).first := by
    rw [← eq]
    simp [Request.read]
  have k : Initialized s (reserved s) := initial_effect s live
  have h := bounds_effect (reserved s) k.live (by rw [k.pc,BitVec.add_assoc];exact clip)
    (by rw [k.pc,BitVec.add_assoc];exact loop)
  have a : (reserved s).regs.get .rbp = BitVec.ofNat 64 (request s).first :=
    k.first.trans ((byteView_read64 _ _).trans first)
  have b : clipped ((reserved s).regs.get .r13) (lengthAt (reserved s)) ((reserved s).regs.get .rax) =
      BitVec.ofNat 64 (request s).stop := by
    rw [k.bound,lengthAt,k.memory,k.countPtr,k.capacity,byteView_read64,byteView_read64,byteView_read64]
    exact count
  refine ⟨?_,?_,congrArg byteView (h.memory.trans k.memory),?_,h.live.trans live.symm⟩
  · rw [started,h.pc,k.pc,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) [started,h.regs,Regs.get_set_ne,k.stack,layoutAt,Stack.low]
  · constructor <;> simp only [started,h.regs]
    all_goals simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,a,b,k.source,k.dest]
    all_goals rfl

theorem Started.cursor (h : Started s t) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) :
    Cursor (request s) (byteView s.mem) (byteView t.mem) (request s).first := by
  rw [h.memory]
  exact begin_cursor v apart (saved_outside s room)

end Crypto.BlsKeyCacheFill.X86_64
