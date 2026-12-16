import Proofs.KzgComputeChallenge.ARMFinish
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (movz)
def tiny := [movz .x0 1]
theorem tiny_checked : Crypto.Poly1305.ARM64.checkStraightLine image 184 tiny = true := by decide +kernel
def tinyTrace (base sp : Word) : Trace := [straightObs (base + 184#64) sp]
def reject := [movz .x0 13]
theorem reject_checked : Crypto.Poly1305.ARM64.checkStraightLine image 216 reject = true := by decide +kernel
def rejectTrace (base sp : Word) : Trace := [straightObs (base + 216#64) sp]
def successTrace (base sp : Word) : Trace := [straightObs (base + 152#64) sp]

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure Marked (origin : State) (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (es : Trace) (off : Nat) (status : Word)
    (v : State) : Prop where
  run : Step env tick u es v
  intact : Intact c v
  kept : Preserved c u v
  resume : Resume s origin v
  pc : v.pc = base + BitVec.ofNat 64 off
  result : v.readReg64 .x0 = status

theorem mark_success {origin : State} (env : Environment rom base s size) (tick : Nat)

    (h : Intact c u) (r : Resume s origin u) (pc : u.pc = base + 152#64)

    : ∃ v, Marked origin c env tick u (successTrace base u.sp) 156 0 v := by
  have path := straight success_checked pc h.loaded (by exact r.live)
  have trace : decodedEvents success u = successTrace base u.sp := by
    change [straightObs u.pc u.sp] = _
    rw [pc]
    rfl
  rw [trace] at path
  have rights : Allowed rom base s size (successTrace base u.sp) := by
    intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact c.fetch 152 (by decide) (base + 152#64 + 4#64) u.sp
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm
  obtain ⟨site,stack,live,reg⟩ := project proj
  have prior : Anchor origin (runDecoded success u) := ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := prior.projected proj
  refine ⟨v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨stack.trans r.stack,live.trans r.live,anchor.thread,anchor.vectors,anchor.fpsr,anchor.x18⟩,
    site.trans ?_,(reg _).trans ?_⟩
  · change u.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · rfl

theorem mark_tiny (env : Environment rom base s size) (tick : Nat)

    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 184#64)

    : ∃ v, Marked s c env tick u (tinyTrace base u.sp) 188 1 v := by
  have path := straight tiny_checked pc h.loaded (by exact r.live)
  have trace : decodedEvents tiny u = tinyTrace base u.sp := by
    change [straightObs u.pc u.sp] = _
    rw [pc]
    rfl
  rw [trace] at path
  have rights : Allowed rom base s size (tinyTrace base u.sp) := by
    intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact c.fetch 184 (by decide) (base + 184#64 + 4#64) u.sp
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm
  obtain ⟨site,stack,live,reg⟩ := project proj
  have prior : Anchor s (runDecoded tiny u) := ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := prior.projected proj
  refine ⟨v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨stack.trans r.stack,live.trans r.live,anchor.thread,anchor.vectors,anchor.fpsr,anchor.x18⟩,
    site.trans ?_,(reg _).trans ?_⟩
  · change u.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · rfl

theorem mark_reject (env : Environment rom base s size) (tick : Nat)

    (h : Intact c u) (r : Resume s s u) (pc : u.pc = base + 216#64)

    : ∃ v, Marked s c env tick u (rejectTrace base u.sp) 220 13 v := by
  have path := straight reject_checked pc h.loaded (by exact r.live)
  have trace : decodedEvents reject u = rejectTrace base u.sp := by
    change [straightObs u.pc u.sp] = _
    rw [pc]
    rfl
  rw [trace] at path
  have rights : Allowed rom base s size (rejectTrace base u.sp) := by
    intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact c.fetch 216 (by decide) (base + 216#64 + 4#64) u.sp
  obtain ⟨v,run,proj,same⟩ := move env tick path rights
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (same p hit).symm
  obtain ⟨site,stack,live,reg⟩ := project proj
  have prior : Anchor s (runDecoded reject u) := ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have anchor := prior.projected proj
  refine ⟨v,run,h.transport eq,Preserved.of_cells c eq,
    ⟨stack.trans r.stack,live.trans r.live,anchor.thread,anchor.vectors,anchor.fpsr,anchor.x18⟩,
    site.trans ?_,(reg _).trans ?_⟩
  · change u.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · rfl

#print axioms mark_reject
#print axioms mark_tiny
#print axioms mark_success

end Crypto.Kzg.ComputeChallenge.ARM64
