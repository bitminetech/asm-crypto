import Proofs.BlsKeyCacheFill.RISCVLaunch

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def savedMemory (s : CPU) := (saved s).mem

theorem saved_frame (s : CPU) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea s.mem (saved s).mem := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (Nat.le_trans (by decide : 13*8 ≤ 112) delta)

theorem saved_outside (s : CPU) (room : (layoutAt s).Good) :
    Outside (layoutAt s).area s.mem (savedMemory s) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  exact fun p hp => saved_frame s room p (fun h => hp (room.inside _ _ fits p h))

theorem saved_request (s : CPU) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) : Request.read (savedMemory s) (args s) = request s :=
  v.read_eq (fun p hp => saved_outside s room p (apart.2 p (.inl hp)))

def reserved (s : CPU) := execute (saveCode ++ pointers) s
def started (s : CPU) := bounded (reserved s)

structure Started (s t : CPU) : Prop where
  pc : t.pc = s.pc+56#64
  stack : t.reg 2#5 = (layoutAt s).low
  memory : t.mem = savedMemory s
  regs : Registers (request s) (request s).first t

theorem start_effect (s : CPU) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) :
    Started s (started s) := by
  have eq := saved_request s room v apart
  have count := request_stop (savedMemory s) (args s)
  rw [eq] at count
  have first : (savedMemory s).read64 (args s).firstPtr = BitVec.ofNat 64 (request s).first := by
    rw [← eq]
    simp [Request.read]
  have h := initialized_bounds (initial_effect s)
  exact ⟨h.pc,h.stack,h.memory,⟨h.keys,h.first.trans first,h.bound.trans count,h.cache⟩⟩

theorem Started.cursor (h : Started s t) (room : (layoutAt s).Good) (v : (request s).Valid)
    (apart : Apart (request s) (layoutAt s).area) :
    Cursor (request s) s.mem t.mem (request s).first := by
  rw [h.memory]
  exact begin_cursor v apart (saved_outside s room)

end Crypto.BlsKeyCacheFill.RISCV64
