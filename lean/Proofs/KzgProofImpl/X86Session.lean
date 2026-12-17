import Proofs.KzgProofImpl.Agreement
import Proofs.KzgProofImpl.X86Outer
import Proofs.KzgProofImpl.X86Middle
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open Crypto.X86_64 (Environment ReportedAccess byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (shifted)
open Crypto.Kzg.Evaluate.X86_64 (same_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {es fs gs : List Event} {m n : Mem} {a : Edge}


def scope (c : Context) (rom : Val → Prop) : BorrowScope where
  shared p := c.req.shared p ∨ rom p ∨ (Region.mk (c.entry.regs.get .rsp) 8).Contains p
  exclusive p := c.frame.area.Contains p ∨ c.req.writable p

structure Session (c : Context) where
  rom : Val → Prop
  env : Environment (scope c rom)
  rights : ScopedAuthority (scope c rom) c.auth
  held : CodeHeld c.adx c.base (scope c rom)
  separate : ∀ p, (scope c rom).exclusive p → ¬(scope c rom).shared p

abbrev Session.area (j : Session c) := scope c j.rom

variable {j : Session c}

def Allowed (j : Session c) (es : List Event) :=
  ∀ e ∈ es, CallAccess j.area (ReportedAccess e.1 e.2.1 e.2.2)

structure RegionMap (j : Session c) (b : BorrowScope) : Prop where
  cover : ∀ p, b.protected p → j.area.protected p
  own : ∀ p, b.exclusive p → j.area.exclusive p

variable {b : BorrowScope}

def RegionMap.shift (h : RegionMap j b) (k : Nat) : Environment b :=
  shifted j.env k h.cover h.own

theorem RegionMap.allowed (h : RegionMap j b)
    (ok : ∀ e ∈ es, CallAccess b (ReportedAccess e.1 e.2.1 e.2.2)) : Allowed j es := by
  intro e present
  have a := ok e present
  exact ⟨fun p hp => h.cover p (a.1 p hp),fun p hp => h.own p (a.2.1 p hp),a.2.2⟩

def Held (j : Session c) (u : Cpu) (m : Mem) := KeepsBorrowed j.area u.mem.read m.read

theorem Held.data (h : Held j u m) : Still c.req (view u) (byteView m) := by
  intro p hp
  exact same_cells (h p (hp.elim (fun x => .inl (.inl x)) (fun x => .inr (.inr x))))

theorem Held.link (h : Held j u m) (l : Layout c.req c.frame)
    (sp : u.regs.get .rsp = c.frame.low - 8#64) :
    m.readSize .q (u.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  apply same_cells
  apply h
  rw [sp]
  have k := l.good.link (by change 8 ≤ 1488;decide)
  exact .inr (.inl (l.child _ (k.inside _ (caller_region_contains_offset _ k.valid i.val i.isLt))))

def Loaded (j : Session c) (u : Cpu) :=
  ∀ p, j.rom p → (view u).cells p = (view c.entry).cells p

theorem Held.loaded (h : Held j u m) (stable : Unchanged c.req c.frame (view c.entry) (view u)) :
    Loaded j {u with mem := m} := by
  intro p hp
  have sh : j.area.shared p := .inr (.inl hp)
  have no (x : j.area.exclusive p) := j.separate p x sh
  exact (same_cells (h p (.inl sh))).trans
    (stable p (fun x => no (.inl x)) (fun x => no (.inr x)))

private theorem find_subset (xs : List (Val × BitVec 8)) (f : Val → Bool) (p : Val) :
    (xs.filter (fun x => f x.1)).find? (fun x => x.1 == p) =
      if f p then xs.find? (fun x => x.1 == p) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x.1 = p
    · simp [List.filter_cons,List.find?_cons,eq]
      cases k : f p <;> simp [k,List.find?_cons,ih,eq]
    · cases k : f x.1 <;> simp [k,List.filter_cons,List.find?_cons,eq,ih]

noncomputable def overlay (j : Session c) (s t : Cpu) : Cpu := by
  classical
  exact {t with mem := ⟨(t.mem.bytes.filter (fun x => decide (j.area.protected x.1))) ++
    s.mem.bytes.filter (fun x => decide (¬j.area.protected x.1))⟩}

theorem overlay_in (j : Session c) (s t : Cpu) (p : Val) (hp : j.area.protected p) :
    (overlay j s t).mem.read p = t.mem.read p := by
  classical
  simp only [overlay,Mem.read,List.find?_append,find_subset t.mem.bytes (fun q => decide (j.area.protected q)) p,
    find_subset s.mem.bytes (fun q => decide (¬j.area.protected q)) p,hp]
  simp

theorem overlay_out (j : Session c) (s t : Cpu) (p : Val) (hp : ¬j.area.protected p) :
    (overlay j s t).mem.read p = s.mem.read p := by
  classical
  simp only [overlay,Mem.read,List.find?_append,find_subset t.mem.bytes (fun q => decide (j.area.protected q)) p,
    find_subset s.mem.bytes (fun q => decide (¬j.area.protected q)) p,hp]
  simp


theorem overlay_held (j : Session c) (u t : Cpu) : Held j (overlay j u t) t.mem :=
  fun p hp => (overlay_in _ _ _ p hp).symm

theorem overlay_frame (h : Held j u m) (map : RegionMap j b)
    (out : ∀ p, j.area.protected p → ¬b.exclusive p → t.mem.read p = m.read p)
    (p : Val) (off : ¬b.exclusive p) : (view (overlay j u t)).cells p = (view u).cells p := by
  apply same_cells
  by_cases ok : j.area.protected p
  · rw [overlay_in _ _ _ _ ok]
    exact (out p ok off).trans (h p ok)
  · exact overlay_out _ _ _ p ok

theorem Active.resume_overlay (h : Active c u) (stable : Preserved c.req c.frame (view u) (view t)) :
    Active c t := by
  have eq (p) (ro : ¬c.auth.writable p) : t.mem.read p = u.mem.read p := by
    have no (x : c.frame.area.Contains p ∨ c.req.writable p) := ro (h.ready.write p x).2
    have e := stable.frame p (fun x => no (.inl x)) (fun x => no (.inr x))
    simpa only [view,byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using e
  exact ⟨h.ready.transport eq stable.frame,fun p hp => (stable.saved p hp).trans (h.saved p hp)⟩

end Crypto.Kzg.ProofImpl.X86_64
