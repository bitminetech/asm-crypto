import Proofs.KzgEvaluate.X86Registers
import Proofs.KzgEvaluate.Preserved
import Proofs.X86_64.Memory64

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack slot FieldCall Outside load_same flip_disjoint)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open X86

def cell (o : Cpu) := (layoutAt o).part 432 8

theorem cell_eq (o : Cpu) : cell o = ⟨(layoutAt o).low + 32#64,8⟩ :=
  Stack.base (layoutAt o) 32 8

variable {o s t : Cpu} {m n : Arm64.Memory} {i : Nat} {k : Field}
  {v : EthLib.Cryptography.Bls.Fr}

structure CounterSpace (o : Cpu) : Prop where
  valid : (cell o).Valid
  inside : ∀ p, (cell o).Contains p → (layoutAt o).area.Contains p
  above : (layoutAt o).callee.Disjoint (cell o)
  saved : (cell o).Disjoint (layoutAt o).savedArea
  temp : (temp (layoutAt o)).Disjoint (cell o)
  acc : (acc (layoutAt o)).Disjoint (cell o)

theorem space (l : Layout (request o) (layoutAt o)) : CounterSpace o := by
  have g := l.good
  refine ⟨g.extent 432 8 (by change 432 + 8 ≤ 520; decide),
    g.inside 432 8 (by change 432 + 8 ≤ 520; decide),
    g.separate 0 400 432 8 (by decide) (by change 432 + 8 ≤ 520; decide),
    g.separate 432 8 472 48 (by decide) (by change 472 + 48 ≤ 520; decide),?_,?_⟩
  · rw [temp_eq]
    exact g.separate 400 32 432 8 (by decide) (by change 432 + 8 ≤ 520; decide)
  · rw [acc_eq]
    exact flip_disjoint (g.separate 432 8 440 32 (by decide) (by change 440 + 32 ≤ 520; decide))

theorem cell_dest (l : Layout (request o) (layoutAt o)) (hi : i < 4096) (op : Field) :
    (op.dest (request o) (layoutAt o) i).Disjoint (cell o) := by
  have c := space l
  cases op with
  | scale | add | factor => exact c.temp
  | weight | minus => exact c.acc
  | finish => exact fun p hit => l.apart p (.inr (.inr hit.1)) (c.inside p hit.2)
  | sub =>
    intro p hit
    have hp : (request o).factors.Contains p :=
      Crypto.HMACSHA256.regionSlice_inside _ _ _ l.valid.factors
        (by change 32 * i + 32 ≤ 131072; omega) p hit.1
    exact l.apart p (.inr (.inl (l.valid.factorPart p hp))) (c.inside p hit.2)

theorem Registers.counter_eq (r : Registers o s) : counter s = (cell o).base := by
  rw [counter,r.stack,cell_eq]

theorem Registers.index_eq (r : Registers o s) :
    index s = (byteView s.mem).read64 (cell o).base := by
  rw [index,byteView_read64,r.counter_eq]

theorem index_same (l : Layout (request o) (layoutAt o)) (a : Registers o s) (b : Registers o t)
    (same : ∀ p, (cell o).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    index t = index s := by
  rw [a.index_eq,b.index_eq]
  simpa using load_same (cell o) (space l).valid 0 (by change 0+8 ≤ 8; decide) same

theorem index_field (l : Layout (request o) (layoutAt o)) (hi : i < 4096)
    (a : Registers o s) (b : Registers o t)
    (call : FieldCall (layoutAt o) (k.dest (request o) (layoutAt o) i) (byteView s.mem) (byteView t.mem) v) :
    index t = index s :=
  index_same l a b fun p hp => call.unchanged p (fun h => (space l).above p ⟨h,hp⟩)
    (fun h => cell_dest l hi k p ⟨h,hp⟩)

theorem index_copy (l : Layout (request o) (layoutAt o)) (a : Registers o s) (b : Registers o t)
    (h : Outside (request o).dest (byteView s.mem) (byteView t.mem)) : index t = index s :=
  index_same l a b fun p hp => h p (fun hit =>
    l.apart p (.inr (.inr hit)) ((space l).inside p hp))

theorem tick_outside (l : Layout (request o) (layoutAt o)) (w : Address) (m : Arm64.Memory) :
    Outside (cell o) m (m.write64 (cell o).base w) := by
  have eq : writeWords m (cell o).base (fun _ => w) 1 = m.write64 (cell o).base w := by
    simp [writeWords]
  rw [← eq]
  intro p hp
  exact writeWords_outside _ _ _ 1 p (caller_outside_delta (cell o) (space l).valid p hp)

theorem tick_index (a : Registers o s) (b : Registers o t) (w : Address)
    (e : byteView t.mem = (byteView s.mem).write64 (counter s) w) : index t = w := by
  rw [b.index_eq,e,← a.counter_eq,← byteView_write64,← byteView_read64,read64_write64]

end Crypto.Kzg.Evaluate.X86_64
