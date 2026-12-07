import Proofs.P256PointLoad.X86Started
import Proofs.P256PointLoad.X86CoordinatePath

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

private theorem coordinate_grants {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s)
    (second : Bool) : ∀ a ∈ inputReads (s.regs.get .rbp) (inputOffset second) ++ modulusReads (s.regs.get .r15),
      DataPermitted c.authority a := by
  intro event present
  rcases List.mem_append.mp present with input | constants
  · rw [engine.input, inputReads] at input
    obtain ⟨off, member, rfl⟩ := List.mem_map.mp input
    have fits : off + 8 ≤ 65 := by
      cases second <;> simp [inputOffset] at member <;> omega
    exact permits_read c.readInput off 8 fits
  · rw [engine.pool] at constants
    have words : modulusReads (tableAt base).base =
        ([0, 8, 16, 24] : List Nat).map (fun off => ⟨false, (tableAt base).base + BitVec.ofNat 64 off, 8⟩) := rfl
    rw [words] at constants
    obtain ⟨off, member, rfl⟩ := List.mem_map.mp constants
    have fits : ∀ start ∈ ([0, 8, 16, 24] : List Nat), start + 8 ≤ 304 := by decide +kernel
    exact permits_read c.readConstants off 8 (fits off member)

def coordinateTrace (second : Bool) (s : Cpu) : List Crypto.X86_64.Event :=
  parentTrace (rangeCheck (inputOffset second) (rejectionOffset second)) s

theorem take_coordinate_observed {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (checkOffset second)) :
    LinkedReplay (family base) c.authority s (coordinateTrace second s)
      (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) ∧
      Engine c (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) ∧
      CheckedCoordinate (inputOffset second) (rejectionOffset second) s
        (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) := by
  have atReturn : canonical (base + 494#64) = true := ((c.executable .parent).code 494 (by decide +kernel)).1
  have target : canonical (s.rip + 66#64 + rejectionOffset second) = true := by
    rw [site]
    cases second <;> simpa only [checkOffset, rejectionOffset, Bool.false_eq_true, if_true, if_false,
      BitVec.add_assoc, BitVec.reduceAdd] using atReturn
  have code : Crypto.Poly1305.X86_64.CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  obtain ⟨events, replay⟩ := coordinate_replay second site engine.running target (engine.images .parent) code
    (coordinate_grants engine second)
  have path : LinkedReplay (family base) c.authority s (coordinateTrace second s)
      (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) := by
    unfold coordinateTrace
    rw [← parent_trace replay]
    exact parent_linked replay
  have effect := read_and_check s (inputOffset second) (rejectionOffset second) engine.running target
  refine ⟨path, ⟨fun r => path.keeps_code (c.executable r) (engine.images r),
    effect.input.trans engine.input, effect.output.trans engine.output, effect.pool.trans engine.pool,
    effect.stack.trans engine.stack, effect.live, ?_⟩, effect⟩
  intro p held
  rw [effect.memory]
  exact engine.saved p held

theorem take_coordinate {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (checkOffset second)) :
    ∃ events, LinkedReplay (family base) c.authority s events
      (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) ∧
      Engine c (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) ∧
      CheckedCoordinate (inputOffset second) (rejectionOffset second) s
        (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s) :=
  ⟨_, take_coordinate_observed engine second site⟩

end Crypto.P256.PointLoad.X86_64
