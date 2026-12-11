import Proofs.X25519MulStandard.X86ColumnSchedule
import Proofs.X25519Mul.ProductLayout

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect)
open Crypto.X25519.Add (Word Words B)
open Crypto.X86_64 (counter_frame)

def productSites : List (Nat × Products) :=
  [(0, [(0,0)]), (1, [(0,1),(1,0)]), (2, [(0,2),(1,1),(2,0)]),
   (3, [(0,3),(1,2),(2,1),(3,0)]), (4, [(1,3),(2,2),(3,1)]), (5, [(2,3),(3,2)])]

def columnInstructions (sites : List (Nat × Products)) : List Instr :=
  sites.flatMap (fun (k, pairs) => column k pairs)

theorem product_phases : product = columnInstructions productSites ++ multiplyAccumulate 3 3 ++
    [Crypto.Poly1305.X86_64.saveWord .rsp 48 .r8 5, Crypto.Poly1305.X86_64.saveWord .rsp 56 .r9 5] := by rfl

def leftWords (s : Cpu) : Words := ⟨leftWord s 0, leftWord s 1, leftWord s 2, leftWord s 3⟩

def rightWords (s : Cpu) : Words := ⟨rightWord s 0, rightWord s 1, rightWord s 2, rightWord s 3⟩

theorem column_values (s : Cpu) :
    productSites.map (fun site => columnValue s site.2) = loColumns (leftWords s) (rightWords s) := by
  simp [productSites, loColumns, columnValue, leftWords, rightWords, Nat.add_assoc]

def writeColumns (stack : Word) (m : Mem) : List Nat → List Word → Mem
  | k :: ks, w :: ws => writeColumns stack (m.writeSize .q (stack + BitVec.ofNat 64 (k * 8)) w) ks ws
  | _, _ => m

def writes (m : Mem) (stack : Word) (word : Nat → Word) : Nat → Mem
  | 0 => m
  | n + 1 => (writes m stack word n).writeSize .q (stack + BitVec.ofNat 64 (n * 8)) (word n)

def SpanOutside (memoryAddress stack : Word) : Prop :=
  ∀ i : Fin 4, ∀ j : Fin 8,
    64 ≤ (memoryAddress + BitVec.ofNat 64 (8 * i.val + j.val) - stack).toNat

structure SeparateScratch (s : Cpu) : Prop where
  left : SpanOutside (s.regs.get .rsi) (s.regs.get .rsp)
  right : SpanOutside (s.regs.get .rcx) (s.regs.get .rsp)

theorem SeparateScratch.after {s t : Cpu} {address data : Word}
    (apart : SeparateScratch s) (frame : ColumnStoreFrame s t address data) : SeparateScratch t := by
  constructor
  · rw [frame.left, frame.stack]
    exact apart.left
  · rw [frame.right, frame.stack]
    exact apart.right

private theorem beyond_word (distance : Word) (k : Nat) (hk : k < 8) (beyond : 64 ≤ distance.toNat) :
    8 ≤ (distance - BitVec.ofNat 64 (k * 8)).toNat := by
  have fit : k * 8 < 2 ^ 64 := by omega
  have off : (BitVec.ofNat 64 (k * 8)).toNat = k * 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have room : 8 + k * 8 ≤ 64 := by omega
  have half : k * 8 ≤ distance.toNat := by omega
  have compare : BitVec.ofNat 64 (k * 8) ≤ distance := by
    rw [BitVec.le_def, off]
    exact half
  rw [BitVec.toNat_sub_of_le compare, off]
  exact (Nat.le_sub_iff_add_le half).mpr (room.trans beyond)

private theorem frame_read (m : Mem) (stack source data : Word) (k i : Nat)
    (outside : SpanOutside source stack) (hk : k < 8) (hi : i < 4) :
    (m.writeSize .q (stack + BitVec.ofNat 64 (k * 8)) data).readSize .q
      (source + BitVec.ofNat 64 (i * 8)) = m.readSize .q (source + BitVec.ofNat 64 (i * 8)) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply counter_frame
  rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm i 8]
  exact beyond_word _ _ hk (outside ⟨i,hi⟩ ⟨j,hj⟩)

theorem input_reads {s t : Cpu} {k : Nat} {v : Word}
    (h : ColumnStoreFrame s t (s.regs.get .rsp + BitVec.ofNat 64 (k * 8)) v)
    (outside : SeparateScratch s) (hk : k < 8) (i : Nat) (hi : i < 4) :
    leftWord t i = leftWord s i ∧ rightWord t i = rightWord s i := by
  constructor
  · rw [leftWord, leftWord, h.left, h.memory]
    exact frame_read _ _ _ _ _ _ outside.left hk hi
  · rw [rightWord, rightWord, h.right, h.memory]
    exact frame_read _ _ _ _ _ _ outside.right hk hi

def ColumnSiteSafe (site : Nat × Products) : Prop :=
  site.1 < 8 ∧ site.2.length ≤ 4 ∧ ∀ q ∈ site.2, q.1 < 4 ∧ q.2 < 4

theorem column_sites_safe (site : Nat × Products) (has : site ∈ productSites) : ColumnSiteSafe site := by
  simp only [productSites, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ColumnSiteSafe]

structure StackFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  left : t.regs.get .rsi = s.regs.get .rsi
  right : t.regs.get .rcx = s.regs.get .rcx
  target : t.regs.get .rdi = s.regs.get .rdi
  live : t.ms = none
  reads : ∀ i < 4, leftWord t i = leftWord s i ∧ rightWord t i = rightWord s i

set_option maxHeartbeats 1800000 in
private theorem same_column (s t : Cpu) (ps : Products)
    (agree : ∀ p ∈ ps, (leftWord s p.1).toNat * (rightWord s p.2).toNat =
      (leftWord t p.1).toNat * (rightWord t p.2).toNat) :
    columnValue s ps = columnValue t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [columnValue, List.foldr_cons]
    have step := ih (fun q hit => agree q (List.mem_cons_of_mem _ hit))
    unfold columnValue at step
    rw [agree p List.mem_cons_self, step]

set_option maxRecDepth 8192 in
theorem columns_schedule (s : Cpu) (sites : List (Nat × Products))
    (safe : ∀ q ∈ sites, ColumnSiteSafe q)
    (small : (readAccumulator s).value < B ^ 2) (live : s.ms = none) (outside : SeparateScratch s) :
    let arithmetic := normalized (sites.map (fun site => columnValue s site.2)) (readAccumulator s).value
    let t := execute (columnInstructions sites) s
    (readAccumulator t).value = arithmetic.2 ∧ (readAccumulator t).value < B ^ 2 ∧
      StackFrame s t ∧ t.mem = writeColumns (s.regs.get .rsp) s.mem (sites.map Prod.fst) arithmetic.1 := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, small, ⟨rfl, rfl, rfl, rfl, live, fun _ _ => ⟨rfl,rfl⟩⟩, rfl⟩
  | cons q tail ih =>
    obtain ⟨k, ps⟩ := q
    have current := safe (k, ps) (List.mem_cons_self)
    let m := execute (column k ps) s
    obtain ⟨carry, less, frame⟩ := column_effect s k ps live current.2.1 small
    change (readAccumulator m).value = _ at carry
    change (readAccumulator m).value < _ at less
    change ColumnStoreFrame s m .. at frame
    have remSafe : ∀ q ∈ tail, ColumnSiteSafe q := fun q hit => safe q (List.mem_cons_of_mem _ hit)
    have reads := input_reads frame outside current.1
    have columnsAgree : tail.map (fun q => columnValue m q.2) = tail.map (fun q => columnValue s q.2) := by
      apply List.map_congr_left
      intro q hit
      have agree (p : Nat × Nat) (inColumn : p ∈ q.2) :
          (leftWord m p.1).toNat * (rightWord m p.2).toNat =
            (leftWord s p.1).toNat * (rightWord s p.2).toNat := by
        have indices := (remSafe q hit).2.2 p inColumn
        rw [(reads p.1 indices.1).1, (reads p.2 indices.2).2]
      exact same_column m s q.2 agree
    have rest := ih m remSafe less frame.live (outside.after frame)
    dsimp only at rest
    rw [columnsAgree, carry] at rest
    obtain ⟨result, resultBound, keeps, memory⟩ := rest
    simp only [columnInstructions, List.flatMap_cons, execute_append, List.map_cons, normalized, writeColumns]
    refine ⟨result, resultBound, ⟨keeps.stack.trans frame.stack, keeps.left.trans frame.left,
      keeps.right.trans frame.right, keeps.target.trans frame.target, keeps.live, ?_⟩, ?_⟩
    · intro i hi
      exact ⟨(keeps.reads i hi).1.trans (reads i hi).1, (keeps.reads i hi).2.trans (reads i hi).2⟩
    · change (execute (columnInstructions tail) m).mem = _
      rw [memory, frame.memory, frame.stack]

end Crypto.X25519.Mul.Standard.X86_64
