import Proofs.BlsXmd.X86Replay

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64 (linear)
open Crypto.Poly1305.X86_64 (scalarShape)

open Crypto.Keccak256 (instructionAt decodedBytes)
variable {part : Section} {base : Val} {a : Authority} {s t u : Cpu}
  {off : Nat} {i : Instr} {ops : List Instr}

private theorem decoded_bytes {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (found : Crypto.X86_64.FieldReplay.decodeAt decoder bytes off = some i) : Nonempty (Crypto.Keccak256.DecodedBytes decoder Instr.len bytes 0 off i) := by
  unfold Crypto.X86_64.FieldReplay.decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

private theorem decoded_extent {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {off : Nat} {i : Instr}
    (atSite : Crypto.X86_64.FieldReplay.decodeAt decoder bytes off = some i) : off + i.len ≤ byteLength bytes := by
  obtain ⟨range⟩ := decoded_bytes atSite
  have length := congrArg byteLength range.partition
  have start : off = byteLength range.before := by simpa using range.address
  rw [start, ← range.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega


def Granted (a : Authority) (d : DataAccess) : Prop :=
  ∀ p, DataByte d p → canonical p = true ∧ if d.write then a.writable p else a.readable p

def accesses (ops : List Instr) (s : Cpu) := (rangeEvents ops s).flatMap (fun e => e.2.2)

theorem fetch_grant (text : CodeAuthority (chunks part) base a)
    (parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks part) off = some i)
    (pc : s.rip = base + BitVec.ofNat 64 off) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j,hj,rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound := decoded_extent parsed
  exact text.code (off + j) (by change j < i.len at hj; omega)

theorem live_before (finish : (X86.run ops s).ms = none) : s.ms = none := by
  induction ops generalizing s with
  | nil => exact finish
  | cons i rest ih =>
    have next : (step i s).ms = none := ih finish
    cases h : s.ms with
    | none => rfl
    | some e => simp [step, Cpu.stopped,h] at next

theorem Ready.of_accesses (check : checkSequence part off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (text : CodeAuthority (chunks part) base a)
    (finish : (X86.run ops s).ms = none)
    (perm : ∀ d ∈ accesses ops s, Granted a d) : Ready a s ops := by
  induction ops generalizing s off with
  | nil => trivial
  | cons i rest ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨_,parsed⟩,form⟩,linearTail⟩,later⟩ := check
    obtain ⟨⟨shape,eq⟩,_⟩ := Option.isSome_iff_exists.mp form
    have scalar : Crypto.X86_64.ScalarLeaf i := ⟨shape,eq⟩
    obtain ⟨data,seen⟩ := Crypto.X86_64.scalar_accesses_defined i s scalar
    rw [← Crypto.HMACSHA256.X86_64.scalar_accesses scalar] at seen
    have before := live_before finish
    simp only [accesses, rangeEvents, seen, Option.getD_some, List.flatMap_cons,
      List.mem_append] at perm
    refine ⟨before, ⟨data,seen,fetch_grant text parsed pc,fun d h => perm d (.inl h)⟩,?_⟩
    cases rest with
    | nil => trivial
    | cons j tail =>
      have live : (step i s).ms = none := live_before (ops := j::tail) finish
      have next := Crypto.X86_64.linear_pc scalar before live (by simpa using linearTail)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
      exact ih later next finish (fun d h => perm d (.inr h))

theorem replay (check : checkSequence part off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority (chunks part) base a) (code : loaded (chunks part) base s)
    (finish : (X86.run ops s).ms = none)
    (perm : ∀ d ∈ accesses ops s, Granted a d) :
    LinkedReplay (family part base) a s (rangeEvents ops s) (X86.run ops s) := by
  obtain ⟨_,run,_,rfl⟩ := replay_sequence check pc text code (Ready.of_accesses check pc text finish perm)
  exact run

#print axioms fetch_grant
#print axioms live_before
#print axioms Ready.of_accesses
#print axioms replay

end Crypto.BlsXmd.X86_64
