import Proofs.KzgComputeCellsAndKzgProofs.X86Map
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}

def localStack (s : Cpu) := s.regs.get .rsp - 64#64
def localFrame (s : Cpu) := stackRegion (s.regs.get .rsp) 64

structure Parent (s : Cpu) (n : Nat) : Prop where
  enough : 2416 ≤ (s.regs.get .rsp).toNat
  ready : (buffers s n).Ready

theorem Parent.local_inside (h : Parent s n) :
    ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 64) h.enough (by decide)
  simpa [localFrame,frame] using q

theorem nested_return (stack : u.regs.get .rsp = localStack s) :
    incoming u = regionSlice (localFrame s) 0 8 := by
  simp [incoming,stack,localStack,localFrame,regionSlice,stackRegion]

theorem Parent.link_inside (h : Parent s n) (stack : u.regs.get .rsp = localStack s) :
    ∀ p, (incoming u).Contains p → (frame s).Contains p := by
  rw [nested_return stack]
  exact fun p hit => h.local_inside p (Crypto.HMACSHA256.regionSlice_inside _ _ _
    (Crypto.HMACSHA256.stackRegion_valid _ 64 (Nat.le_trans (by decide) h.enough)) (by change 0 + 8 ≤ 64;decide) p hit)

structure ParseArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = parseBase base
  stack : u.regs.get .rsp = localStack s
  input : u.regs.get .rdi = (buffers s n).input.base
  count : u.regs.get .rsi = countAddress base
  poly : u.regs.get .rdx = (buffers s n).poly.base

namespace ParseArgs
variable (args : ParseArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.BlobToPoly.X86_64.stackArea u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 200).Contains p → _
  rw [args.stack]
  exact stack_child (used := 64) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.BlobToPoly.X86_64.stackArea u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 200).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 64) h.enough (by decide)

theorem input_area : Crypto.Kzg.BlobToPoly.X86_64.inputArea u 4096 = (buffers s n).input := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.inputArea
  rw [args.input]
  all_goals rfl

theorem count_area : Crypto.Kzg.BlobToPoly.X86_64.countArea u = countArea base := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.countArea
  rw [args.count]
  all_goals rfl

theorem output_area : Crypto.Kzg.BlobToPoly.X86_64.outputArea u 4096 = (buffers s n).poly := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.outputArea
  rw [args.poly]
  all_goals rfl

theorem classify (r : Region) (hit : r ∈ Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (parseBase base) u) :
    Fixed rom profile base s r ∨ r = incoming u := by
  rw [parse_fixed base s u args.count] at hit
  rcases List.mem_cons.mp hit with link | hit
  · exact .inr link
  exact .inl (.inr (.inl hit))

theorem delegate (h : Parent s n) :
    Delegated (scope rom profile base s n) (Crypto.Kzg.BlobToPoly.X86_64.scope (parseBase base) u 4096) := by
  constructor
  · intro p shared
    rcases shared with input | shared
    · rw [args.input_area] at input
      exact .inl (.inl input)
    obtain ⟨r,listed,mem⟩ := shared
    rcases args.classify (rom := rom) (profile := profile) r listed with yes | link
    · exact .inl (.inr (.inr ⟨r,yes,mem⟩))
    · rw [link] at mem
      exact .inr (.inl (h.link_inside args.stack p mem))
  · intro p owned
    rcases owned with st | poly
    · exact .inl (args.inside h p st)
    · rw [args.output_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end ParseArgs

structure CoeffArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = coeffBase base
  stack : u.regs.get .rsp = localStack s
  poly : u.regs.get .rdi = (buffers s n).poly.base
  inverseRoots : u.regs.get .rsi = (buffers s n).inverseRoots.base

namespace CoeffArgs
variable (args : CoeffArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.EvalToCoeff.X86_64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 392).Contains p → _
  rw [args.stack]
  exact stack_child (used := 64) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.EvalToCoeff.X86_64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 392).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 64) h.enough (by decide)

theorem poly_area : Crypto.Kzg.EvalToCoeff.X86_64.poly u = (buffers s n).poly := by
  unfold Crypto.Kzg.EvalToCoeff.X86_64.poly
  rw [args.poly]
  all_goals rfl

theorem table_area : Crypto.Kzg.EvalToCoeff.X86_64.table u = (buffers s n).inverseRoots := by
  unfold Crypto.Kzg.EvalToCoeff.X86_64.table
  rw [args.inverseRoots]
  all_goals rfl

theorem classify (r : Region) (hit : r ∈ Crypto.Kzg.EvalToCoeff.X86_64.fixedRegions profile.coeff (coeffBase base) u) :
    Fixed rom profile base s r ∨ r = incoming u := by
  rw [coeff_fixed profile base s u] at hit
  rcases List.mem_cons.mp hit with link | hit
  · exact .inr link
  exact .inl (.inr (.inr (.inl hit)))

theorem delegate (h : Parent s n) :
    Delegated (scope rom profile base s n) (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u) := by
  constructor
  · intro p shared
    obtain ⟨r,listed,mem⟩ := shared
    rcases args.classify (rom := rom) (profile := profile) r listed with yes | link
    · exact .inl (.inr (.inr ⟨r,yes,mem⟩))
    · rw [link] at mem
      exact .inr (.inl (h.link_inside args.stack p mem))
  · intro p owned
    rcases owned with st | table | poly
    · exact .inl (args.inside h p st)
    · rw [args.table_area] at table
      exact .inr (.inl (h.ready.inverseRoots_inside p table))
    · rw [args.poly_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end CoeffArgs


end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
