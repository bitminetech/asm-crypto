import Proofs.KzgG1Lincomb.X86Move
import Proofs.KzgG1Lincomb.X86Public
import Proofs.KzgG1Lincomb.X86Observe
import Proofs.KzgG1Lincomb.X86Control

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.RISCV64 (InfinityModelLoaded)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable (w : Session)
def constant : Region := ⟨w.base + 1024#64,144⟩
def vector := w.req.xs (view (w.entry false))

structure Shared (w : Session) : Prop where
  same : ∀ b, w.req.xs (view (w.entry b)) = w.vector
  fixed : Immutable w.req w.frame w.constant
  aligned : w.constant.base.toNat % 8 = 0
  loaded : ∀ b, InfinityModelLoaded (view (w.entry b)) w.constant.base
  access : ∀ b p, w.constant.Contains p → canonical p = true ∧ (w.auth b).readable p
  locals : 24 + w.frame.saved ≤ w.frame.caller

structure Core (w : Session) (b : Bool) (s : Cpu) : Prop where
  active : w.Active b s
  live : Live s
  stack : s.regs.get .rsp = w.frame.low
  result : s.regs.get .rbx = w.req.result
  points : s.regs.get .rbp = w.req.points
  count : s.regs.get .r12 = word w.req.n
  buf : s.regs.get .r13 = w.req.work + 8#64
  temp : s.regs.get .r14 = w.req.temp.base

structure Here (w : Session) (b : Bool) (s : Cpu) (off : Nat) : Prop extends w.Core b s where
  pc : s.rip = w.base + word off

def counter (s : Cpu) := s.regs.get .r15
def factorBase (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)
def window (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64)
def pointer (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 16#64)
def running (r : Request) (s : Cpu) := True

def offset : Phase → Nat
  | .start => 63
  | .convert _ => 110
  | .scan _ _ => 156
  | .clear _ _ => 213
  | .bucket _ _ => 265
  | .running _ _ => 366
  | .accumulate _ _ => 427
  | .combine _ => 489
  | .twice _ _ => 557
  | .done => 625

def complete (n : Nat) : Phase → Nat
  | .start | .done => 0
  | .convert i => i
  | _ => n

def Mark (s : Cpu) : Phase → Prop
  | .start => s.regs.get .rsi = w.req.scalars
  | .convert i => counter s = word i ∧ factorBase s = w.req.scalars
  | .scan h i => counter s = word i ∧ s.regs.get .r8 = word h ∧ running w.req s
  | .clear h i => counter s = word i ∧ window s = word h ∧ running w.req s ∧ s.regs.get .r11 = w.constant.base
  | .bucket h i | .running h i | .accumulate h i =>
      counter s = word i ∧ window s = word h ∧ running w.req s
  | .combine h => window s = word h ∧ running w.req s ∧ counter s = 0#64
  | .twice h i => counter s = word i ∧ window s = word (h+1) ∧ running w.req s
  | .done => True

structure At (w : Session) (b : Bool) (s : Cpu) (p : Phase) : Prop extends w.Here b s (offset p) where
  mark : w.Mark s p
  converted : Converted w.req w.vector (view s) (complete w.req.n p)

variable {w} {b b' : Bool} {i l : Nat} {S T U : States} {a : Family w}

theorem Core.zero (h : w.Core b s) (z : w.Shared) : HasPoint (view s) w.constant G1.zero := by
  apply infinity
  intro i
  have p := caller_region_contains_offset w.constant z.fixed.valid i.val i.isLt
  have eq := h.active.intact.outside _ (fun a => z.fixed.away _ ⟨a,p⟩) (z.fixed.frozen _ p)
  exact (read8_of_cell _ eq).trans (z.loaded b i)

theorem Core.access (h : w.Core b s) (z : w.Shared) :
    ∀ p, w.constant.Contains p → canonical p = true ∧ (w.auth b).readable p := z.access b

theorem Shared.apart (z : w.Shared) (hi : i < 258) : w.constant.Disjoint (w.req.place i) :=
  fun p hp => ((w.layout.place hi).writable p hp.2).elim (z.fixed.frozen p hp.1)
    (fun hit => z.fixed.away p ⟨hit,hp.1⟩)

def Stable (w : Session) (S T : States) :=
  ∀ i, i < 258 → ∀ b x, HasPoint (view (S b)) (w.req.place i) x → HasPoint (view (T b)) (w.req.place i) x

namespace Family
variable (a : Family w)
def model : Loop w.req.n States (Crypto.X86_64.Event) where
  p b := w.req.src (view (w.entry b))
  x := w.vector
  holds S p := ∀ b, w.At b (S b) p
  has S i b x := HasPoint (view (S b)) (w.req.place i) x
  path S e T := ∀ b, a.path b (S b) e (T b)
  cost := a.cost + 256
  append g h b := a.append (g b) (h b)

def Travel (S T : States) (n : Nat) := ∃ es, (∀ b, a.path b (S b) es (T b)) ∧ es.length ≤ n

variable {a}

theorem Travel.join (h : a.Travel S T i) (g : a.Travel T U l) : a.Travel S U (i+l) := by
  obtain ⟨e,p,ep⟩ := h
  obtain ⟨f,q,fq⟩ := g
  exact ⟨e++f,fun b => a.append (p b) (q b),by rw [List.length_append];omega⟩

theorem Travel.route (h : a.Travel S T i) (ok : i ≤ a.cost+256) : a.model.Route S T 1 := by
  obtain ⟨e,p,le⟩ := h
  exact ⟨e,p,by rw [one_mul];exact le.trans ok⟩

theorem local_path (a : Family w) {events : Bool → Events}
    (h : ∀ b, w.Parent b (S b) (events b) (T b))
    (same : events false = events true) (bound : (events false).length ≤ i) : a.Travel S T i := by
  refine ⟨_,?_,bound⟩
  intro b
  cases b
  · exact a.embed (h false)
  · rw [same]; exact a.embed (h true)

theorem same (eq : ∀ b, view (T b) = view (S b)) : w.Stable S T :=
  fun i _ b v h => by rw [eq];exact h

theorem written {src : Region} (hi : i < 258) (x : Bool → Point)
    (orig : ∀ b, HasPoint (view (S b)) src (x b))
    (cp : ∀ b, Copied src (w.req.place i) (view (S b)) (view (T b))) :
    a.model.Write S T i x := by
  constructor
  · exact fun b => by
      change HasPoint (view (T b)) (w.req.place i) (x b)
      have hv := orig b
      exact ⟨by rw [(cp b).value];exact hv.canonical,by rw [(cp b).value];exact hv.value,hv.curve⟩
  intro l hl diff b v h
  exact HasPoint.move h (same_point (w.layout.place hl).valid (w.layout.place hl).width
    (fun p hp => (cp b).frame p (fun hit => w.layout.place_place hl hi diff p ⟨hp,hit⟩)))

end Family
end Session
end Crypto.Kzg.G1Lincomb.X86_64
