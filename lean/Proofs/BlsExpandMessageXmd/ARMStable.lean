import Proofs.BlsExpandMessageXmd.ARMPath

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

structure Stable (s t : State) : Prop where
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  p0 : t.readReg64 .x0 = s.readReg64 .x0
  p1 : t.readReg64 .x1 = s.readReg64 .x1
  p2 : t.readReg64 .x2 = s.readReg64 .x2
  p3 : t.readReg64 .x3 = s.readReg64 .x3
  p4 : t.readReg64 .x4 = s.readReg64 .x4

variable {s t u : State}

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.sp.trans a.sp,b.mem.trans a.mem,b.live.trans a.live,b.p0.trans a.p0,b.p1.trans a.p1,
   b.p2.trans a.p2,b.p3.trans a.p3,b.p4.trans a.p4⟩

theorem Stable.readable (h : Stable s t) (r : Readable s) : Readable t := by
  constructor <;> simp only [h.mem,h.p0,h.p1,h.p2,h.p3,h.p4]
  · exact r.length
  · exact r.msg
  · exact r.dst
  · exact r.work
  · exact r.output

theorem keep_length (s : State) : Stable s (afterLength s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable1 (s : State) : Stable s (stage1 s) :=
  keep_length s

theorem keep_counts (s : State) : Stable s (afterCounts s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable2 (s : State) : Stable s (stage2 s) :=
  (stable1 s).trans (keep_counts _)

theorem keep_fixed (s : State) : Stable s (afterFixed s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable3 (s : State) : Stable s (stage3 s) :=
  (stable2 s).trans (keep_fixed _)

theorem keep_scratch (s : State) : Stable s (afterScratch s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable4 (s : State) : Stable s (stage4 s) :=
  (stable3 s).trans (keep_scratch _)

theorem keep_output (s : State) : Stable s (afterOutput s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stable5 (s : State) : Stable s (stage5 s) :=
  (stable4 s).trans (keep_output _)


theorem gate_stable (s : State) (p : Path) : Stable s (lastState s p) := by
  cases p
  · exact stable1 s
  · exact stable2 s
  · exact stable3 s
  · exact stable4 s
  · exact stable5 s
  · exact stable5 s

theorem route_code (s : State) :
    (route s).code = status (msg s).toNat (dst s).toNat (len s).toNat (work s).toNat (outSize s).toNat :=
  path_status _ _ _ _ _

theorem route_success (s : State) : route s = .expand ↔
    (len s).toNat ≤ maxLength ∧ required (msg s).toNat (dst s).toNat ≤ (work s).toNat ∧
    24 + (len s).toNat ≤ (outSize s).toNat := admitted _ _ _ _ _

#print axioms Stable.trans
#print axioms Stable.readable
#print axioms keep_length
#print axioms stable1
#print axioms keep_counts
#print axioms stable2
#print axioms keep_fixed
#print axioms stable3
#print axioms keep_scratch
#print axioms stable4
#print axioms keep_output
#print axioms stable5
#print axioms gate_stable
#print axioms route_code
#print axioms route_success

end Crypto.BlsExpandMessageXmd.ARM64
