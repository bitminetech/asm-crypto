import Proofs.BlsMillerDouble.X86Sites
import Proofs.BlsMillerAdd.X86Sites
import Proofs.BlsG2Add.X86Linked
import Proofs.BlsFp2MulFpStandard.X86Linked
import Proofs.BlsFp2NegStandard.X86Replay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4700000

namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)

variable [FeatureProfile]

def delta (k : Bool) (op : BlsMiller.Op) :=
  if k then BlsMillerAdd.X86_64.delta hasADX op else BlsMillerDouble.X86_64.delta hasADX op

def anchor (k : Bool) (s : Cpu) (op : BlsMiller.Op) : Cpu :=
  {s with rip := s.rip + BitVec.ofInt 64 (delta k op)}

def sumDelta : Int :=
  if hasADX then BlsMillerAdd.Image.x86ADXG2AddDelta else BlsMillerAdd.Image.x86G2AddDelta

def sumAnchor (s : Cpu) : Cpu := {s with rip := s.rip + BitVec.ofInt 64 sumDelta}

def wrapper (k : Bool) (base : Val) : Family Unit :=
  { BlsG2Double.X86_64.family base with
    bytes := fun _ => if k then BlsMillerAdd.X86_64.bytes hasADX else BlsMillerDouble.X86_64.bytes hasADX
    decoder := fun _ => if k then BlsMillerAdd.X86_64.decodeChunk else BlsMillerDouble.X86_64.decodeChunk }

inductive Segment (k : Bool) where
  | main
  | addition (dbl : k = false)
  | subtract
  | square
  | multiply
  | scale

variable {k : Bool}

def Segment.Index : Segment k → Type
  | .main => Unit
  | .addition _ => BlsFp2AddStandard.X86_64.ImageId
  | .subtract => BlsFp2SubStandard.X86_64.ImageId
  | .square => BlsFp2SquareStandard.X86_64.ImageId
  | .multiply => BlsFp2MulStandard.X86_64.ImageId
  | .scale => BlsFp2MulFpStandard.X86_64.ImageId

def Segment.family (s : Cpu) : (r : Segment k) → Family r.Index
  | .main => wrapper k s.rip
  | .addition _ => BlsFp2AddStandard.X86_64.family hasADX (anchor k s .add).rip
  | .subtract => BlsFp2SubStandard.X86_64.family hasADX (anchor k s .sub).rip
  | .square => BlsFp2SquareStandard.X86_64.family hasADX (anchor k s .square).rip
  | .multiply => BlsFp2MulStandard.X86_64.family hasADX (anchor k s .mul).rip
  | .scale => BlsFp2MulFpStandard.X86_64.family hasADX (anchor k s .scaleX).rip

inductive Image (k : Bool) where
  | piece (r : Segment k) (i : r.Index)
  | neg (i : BlsFp2NegStandard.X86_64.Image)
  | sum (add : k = true) (i : BlsG2Add.X86_64.Image)

def Image.bytes (s : Cpu) : Image k → List (Array UInt8)
  | .piece r i => (r.family s).bytes i
  | .neg i => i.bytes
  | .sum _ i => i.bytes

def Image.addr (s : Cpu) : Image k → Val
  | .piece r i => (r.family s).address i
  | .neg i => i.address (anchor k s .neg)
  | .sum _ i => i.addr (sumAnchor s)

structure ImageBorrow (k : Bool) (s : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (i : Image k) (j : Nat), j < byteLength (i.bytes s) →
    scope.protected (i.addr s + BitVec.ofNat 64 j)

theorem scale_anchor (k : Bool) (s : Cpu) : anchor k s .scaleY = anchor k s .scaleX := by
  cases k <;> rfl

inductive Path (k : Bool) (start : Cpu) (a : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path k start a s [] s
  | piece {curr mid out : Cpu} {head rest : List Event} (r : Segment k)
      (front : LinkedReplay (r.family start) a curr head mid)
      (tail : Path k start a mid rest out) :
      Path k start a curr (head ++ rest) out
  | neg {curr mid out : Cpu} {head rest : List Event}
      (front : BlsFp2NegStandard.X86_64.Path (anchor k start .neg) a curr head mid)
      (tail : Path k start a mid rest out) :
      Path k start a curr (head ++ rest) out
  | sum {curr mid out : Cpu} {head rest : List Event} (add : k = true)
      (front : BlsG2Add.X86_64.Path (sumAnchor start) a curr head mid)
      (tail : Path k start a mid rest out) :
      Path k start a curr (head ++ rest) out

inductive ScheduledPath (k : Bool) (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath k start a env tick s [] s
  | piece {tick : Nat} {curr mid out : Cpu} {head rest : List Event} (r : Segment k)
      (front : LinkedSchedule (r.family start) a env tick curr head mid)
      (tail : ScheduledPath k start a env (tick + head.length) mid rest out) :
      ScheduledPath k start a env tick curr (head ++ rest) out
  | neg {tick : Nat} {curr mid out : Cpu} {head rest : List Event}
      (front : BlsFp2NegStandard.X86_64.ScheduledPath (anchor k start .neg) a env tick curr head mid)
      (tail : ScheduledPath k start a env (tick + head.length) mid rest out) :
      ScheduledPath k start a env tick curr (head ++ rest) out
  | sum {tick : Nat} {curr mid out : Cpu} {head rest : List Event} (add : k = true)
      (front : BlsG2Add.X86_64.ScheduledPath (sumAnchor start) a env tick curr head mid)
      (tail : ScheduledPath k start a env (tick + head.length) mid rest out) :
      ScheduledPath k start a env tick curr (head ++ rest) out


variable {start curr mid out : Cpu} {a : Authority} {x y : List Event}

theorem Path.append (front : Path k start a curr x mid) (back : Path k start a mid y out) :
    Path k start a curr (x ++ y) out := by
  induction front with
  | nil => exact back
  | piece i h _ ih => simpa only [List.append_assoc] using Path.piece i h (ih back)
  | neg h _ ih => simpa only [List.append_assoc] using Path.neg h (ih back)
  | sum add h _ ih => simpa only [List.append_assoc] using Path.sum add h (ih back)

theorem Path.rights {scope : BorrowScope} (path : Path k start a curr x out)
    (rights : ScopedAuthority scope a) :
    ∀ e ∈ x, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | piece _ h _ ih =>
    intro e he
    exact (List.mem_append.mp he).elim (h.borrowed_accesses rights e) (ih e)
  | neg h _ ih =>
    intro e he
    exact (List.mem_append.mp he).elim (h.rights rights e) (ih e)
  | sum _ h _ ih =>
    intro e he
    exact (List.mem_append.mp he).elim (h.rights rights e) (ih e)

theorem Path.platform (path : Path k start a curr x out) : platformState out = platformState curr := by
  induction path with
  | nil => rfl
  | piece _ h _ ih => exact ih.trans h.keeps_platform
  | neg h _ ih => exact ih.trans h.platform
  | sum _ h _ ih => exact ih.trans h.platform

theorem Path.scheduled (path : Path k start a curr x out) {scope : BorrowScope}
    (env : Environment scope) (rights : ScopedAuthority scope a) (held : ImageBorrow k start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope curr.mem.read m.read) :
    ∃ n, ScheduledPath k start a env tick {curr with mem := m} x {out with mem := n} ∧
      KeepsBorrowed scope out.mem.read n.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m,.nil _ _,same⟩
  | @piece _ _ _ head _ r h _ ih =>
    obtain ⟨mem,scheduled,keeps⟩ := h.scheduled env rights (fun i => held.code (.piece r i)) tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.piece r scheduled after,borrowed⟩
  | @neg _ _ _ head _ h _ ih =>
    obtain ⟨mem,scheduled,keeps⟩ := h.scheduled env rights ⟨fun i => held.code (.neg i)⟩ tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.neg scheduled after,borrowed⟩
  | @sum _ _ _ head _ add h _ ih =>
    obtain ⟨mem,scheduled,keeps⟩ := h.scheduled env rights ⟨fun i => held.code (.sum add i)⟩ tick m same
    obtain ⟨final,after,borrowed⟩ := ih (tick+head.length) mem keeps
    exact ⟨final,.sum add scheduled after,borrowed⟩

#print axioms scale_anchor
#print axioms Path.append
#print axioms Path.rights
#print axioms Path.platform
#print axioms Path.scheduled

end Crypto.BlsMiller.X86_64
