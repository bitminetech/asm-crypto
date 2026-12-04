import Proofs.AES128GHASH.X86.Schedule
import Proofs.X86_64.PlatformFrame

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (DataByte Event ScalarForm ScalarLeaf linear linear_pc scalar_platform_frame)
open Crypto.Poly1305.X86_64 (CodeAuthority execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)

def scalarShape : (op : Op) → Option {shape : ScalarForm // op = shape.op}
  | .bswap sz dst => some ⟨.bswap sz dst, rfl⟩
  | .un .dec sz dst => some ⟨.count false sz dst, rfl⟩
  | .shift .shl sz dst (.imm8 k) => some ⟨.shl sz dst k, rfl⟩
  | op => Crypto.Poly1305.X86_64.scalarShape op

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength imageBytes ∧ off < 2 ^ 64) &&
      (scalarShape i.op).isSome && (rest.isEmpty || linear i) && checkFragment (off + i.len) rest

def DataPermitted (authority : Authority) (access : DataAccess) : Prop :=
  ∀ p, DataByte access p → canonical p = true ∧
    if access.write then authority.writable p else authority.readable p

def DataGrants (authority : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
    (∃ data, accesses s i = some data ∧ ∀ a ∈ data, DataPermitted authority a) ∧
      DataGrants authority rest (X86.step i s)

theorem data_grants_append (authority : Authority) (front back : List Instr) (s : Cpu) :
    DataGrants authority (front ++ back) s ↔ DataGrants authority front s ∧
      DataGrants authority back (execute front s) := by
  induction front generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i rest ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

theorem register_only_grant {authority : Authority} {s : Cpu} {i : Instr}
    (none : accesses s i = some []) :
    ∃ data, accesses s i = some data ∧ ∀ a ∈ data, DataPermitted authority a :=
  ⟨[], none, fun _ h => (List.not_mem_nil h).elim⟩

theorem scalar_direction (i : Instr) (s : Cpu) (shape : ScalarLeaf i) :
    (X86.step i s).flags.df = s.flags.df :=
  congrArg (fun parts => parts.2.2.2.2.2) (scalar_platform_frame i s shape)

theorem replay_fragment {base : Val} {s : Cpu} {authority : Authority} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded base s)
    (code : CodeAuthority imageBytes base authority) (data : DataGrants authority ops s)
    (live : (execute ops s).ms = none) (direction : s.flags.df = false) :
    ∃ events, Replay base authority s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, fit, bound⟩, found⟩, completes⟩, next⟩ := check
    obtain ⟨⟨seen, reads, allowed⟩, tailGrant⟩ := data
    obtain ⟨⟨form, shape⟩, _⟩ := Option.isSome_iff_exists.mp found
    have scalar : ScalarLeaf i := ⟨form, shape⟩
    have loaded := fetch_loaded image pc bound parsed
    have actual : s.ms = none := execute_live_before (i :: rest) s live
    have everyone : PermittedAccesses authority s i seen := ⟨code_fetch_grant code pc fit, allowed⟩
    let after := X86.step i s
    have first : Replay base authority s [i] [⟨s.rip, i, seen⟩] after :=
      .step actual direction loaded (.common (.scalar scalar)) reads everyone (.nil _)
    cases rest with
    | nil => exact ⟨_, first⟩
    | cons nextOp tail =>
      have progressed : after.ms = none := execute_live_before (nextOp :: tail) after live
      have forward : after.rip = base + BitVec.ofNat 64 (off + i.len) := by
        rw [show after.rip = _ from linear_pc scalar actual progressed (by simpa using completes),
          pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have nextDF : after.flags.df = false := (scalar_direction i s scalar).trans direction
      obtain ⟨_, remaining⟩ := ih next forward (first.keeps_code code image) tailGrant live nextDF
      exact ⟨_, first.append remaining⟩

#print axioms replay_fragment
end AES128GHASH.X86_64
