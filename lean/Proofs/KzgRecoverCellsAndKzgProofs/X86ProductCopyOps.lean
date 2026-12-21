import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductWrite
import Proofs.KzgFrPow.X86Fragments
import Proofs.KzgShiftVals.X86Copy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy
open Blocks (Context Installed)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ObservedByte)
open Crypto.X86_64.FieldReplay (fetch fetch_loaded decodeAt)
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.FrPow.X86_64 (LinkedForm checkedSIMD)
open private simd_pc simd_form from Proofs.KzgFrPow.X86Fragments

inductive Walk (c : Context) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Walk c s [] s
  | step {s t : Cpu} {i : Instr} {log : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch decodeChunk (Calls.bytes c.adx .recover) c.base s = some i)
      (form : LinkedForm s i data) (grants : PermittedAccesses c.auth s i data)
      (later : Walk c (X86.step i s) log t) :
      Walk c s ((s.rip,i,data) :: log) t

def checked (image : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2^64 ∧ decodeAt decodeChunk image off = some i) && checkedSIMD i &&
      checked image (off + i.len) tail

def Ready (c : Context) : Cpu → List Instr → Prop
  | _, [] => True
  | s, i :: rest => s.ms = none ∧
      (∃ a, accessed i s = some a ∧ PermittedAccesses c.auth s i a) ∧
      Ready c (X86.step i s) rest

def trace : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip,i,(accessed i s).getD []) :: trace rest (X86.step i s)

variable {c : Context} {s t : Cpu} {log : List Event} {off : Nat} {ops : List Instr}

theorem preserve {i : Instr} {data : List DataAccess} (live : s.ms = none)
    (form : LinkedForm s i data) (rights : PermittedAccesses c.auth s i data)
    (image : Installed c s) : Installed c (X86.step i s) := by
  intro j inside
  let q := c.base + BitVec.ofNat 64 j
  have free : ¬ObservedByte data true q := by
    rintro ⟨a,present,writes,witness⟩
    have allowed := (rights.2 a present q witness).2
    exact c.text.separate q (c.text.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((X86.step i s).mem.read q) = _
  rw [form.frame live q free]
  exact image j inside

theorem replay (check : checked (Calls.bytes c.adx .recover) off ops = true)
    (pc : s.rip = c.base + BitVec.ofNat 64 off) (image : Installed c s) (ready : Ready c s ops) :
    Walk c s (trace ops s) (X86.run ops s) ∧ Installed c (X86.run ops s) := by
  induction ops generalizing off s with
  | nil => exact ⟨.nil _,image⟩
  | cons i tail ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨⟨small,parsed⟩,valid⟩,next⟩ := check
    obtain ⟨live,⟨a,seen,rights⟩,rest⟩ := ready
    have kind := simd_form valid seen
    have pos : (X86.step i s).rip = c.base + BitVec.ofNat 64 (off + i.len) := by
      rw [simd_pc valid live,pc,BitVec.add_assoc,BitVec.ofNat_add]
    obtain ⟨ran,after⟩ := ih next pos (preserve live kind rights image) rest
    rw [trace,seen,Option.getD_some]
    exact ⟨.step live (fetch_loaded image pc small parsed) kind rights ran,after⟩

def moves : List Instr :=
  [⟨.vload .dqu .x0 {base := some .r13,disp := 1582112},9⟩,
   ⟨.vstore .dqu {base := some .rdi} .x0,4⟩,
   ⟨.vload .dqu .x0 {base := some .r13,disp := 1582128},9⟩,
   ⟨.vstore .dqu {base := some .rdi,disp := 16} .x0,5⟩]

open Pointwise (Stage)

def offset : Stage → Nat
  | .times => 989
  | .quotient => 1237

theorem linked (adx : Bool) (b : Stage) : checked (Calls.bytes adx .recover) (offset b) moves = true := by
  cases b <;> cases adx <;> decide +kernel

#print axioms preserve
#print axioms replay
#print axioms linked
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.ProductCopy
