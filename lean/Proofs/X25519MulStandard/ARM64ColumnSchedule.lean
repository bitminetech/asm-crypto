import Proofs.X25519MulStandard.ARM64ColumnStep
import Proofs.ARM64.ImportedFetchMemory

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (B Word Words)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)

abbrev Products := List (Arm64.Reg × Arm64.Reg)

def productSites : List (Word × Products) :=
  [(0, [(.x3,.x7)]), (8, [(.x3,.x8), (.x4,.x7)]),
   (16, [(.x3,.x9), (.x4,.x8), (.x5,.x7)]),
   (24, [(.x3,.x10), (.x4,.x9), (.x5,.x8), (.x6,.x7)]),
   (32, [(.x4,.x10), (.x5,.x9), (.x6,.x8)]),
   (40, [(.x5,.x10), (.x6,.x9)])]

def columnInstructions (sites : List (Word × Products)) : List Arm64.Instr :=
  sites.flatMap (fun (off, pairs) => column off pairs)

theorem product_phases : product = columnInstructions productSites ++
    multiplyAccumulate .x6 .x10 ++ [.stp .W64 .x11 .x12 (.Offset .sp 48)] := by rfl

def writeColumns (base : Word) (m : Arm64.Memory) : List Word → List Word → Arm64.Memory
  | off :: offsets, value :: values => writeColumns base (m.write64 (base + off) value) offsets values
  | _, _ => m

def ColumnSiteSafe (site : Word × Products) : Prop :=
  site.2.length ≤ 4 ∧ ∀ p ∈ site.2, p.1 ∈ leftRegisters ∧ p.2 ∈ rightRegisters

theorem column_sites_safe (site : Word × Products) (has : site ∈ productSites) :
    ColumnSiteSafe site := by
  simp only [productSites, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ColumnSiteSafe, leftRegisters, rightRegisters]

theorem column_values (s : Arm64.State) :
    productSites.map (fun site => columnValue s site.2) = loColumns (leftWords s) (rightWords s) := by
  simp [productSites, loColumns, columnValue, leftWords, rightWords, Nat.add_assoc]

theorem writable_after_word (m : Arm64.Memory) (address value target : Word) :
    (m.write64 address value).canWrite target 8 = m.canWrite target 8 :=
  Crypto.ARM64.Imported.canWrite_writeSized m .X64 address value target 8

set_option maxRecDepth 8192 in
theorem columns_schedule (s : Arm64.State) (sites : List (Word × Products))
    (safe : ∀ q ∈ sites, ColumnSiteSafe q)
    (small : (readAccumulator s).value < B ^ 2)
    (align : s.spAligned = true)
    (writable : ∀ q ∈ sites, s.mem.canWrite (s.sp + q.1) 8 = true) :
    let arithmetic := normalized (sites.map (fun site => columnValue s site.2)) (readAccumulator s).value
    let t := runDecoded (columnInstructions sites) s
    (readAccumulator t).value = arithmetic.2 ∧ (readAccumulator t).value < B ^ 2 ∧
      ColumnsFrame s t ∧ t.mem = writeColumns s.sp s.mem (sites.map Prod.fst) arithmetic.1 := by
  induction sites generalizing s with
  | nil =>
    exact ⟨rfl, small, ⟨Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _, rfl, rfl⟩, rfl⟩
  | cons q tail ih =>
    obtain ⟨off, ps⟩ := q
    have current := safe (off, ps) (List.mem_cons_self)
    let m := runDecoded (column off ps) s
    obtain ⟨carry, less, frame, store⟩ := column_step s off ps current.2 current.1 small align
      (writable (off, ps) List.mem_cons_self)
    change (readAccumulator m).value = _ at carry
    change (readAccumulator m).value < _ at less
    change ColumnsFrame s m at frame
    change m.mem = _ at store
    have remSafe : ∀ q ∈ tail, ColumnSiteSafe q := fun q hit => safe q (List.mem_cons_of_mem _ hit)
    have remWrite : ∀ q ∈ tail, m.mem.canWrite (m.sp + q.1) 8 = true := by
      intro q hit
      rw [store, frame.stack, writable_after_word]
      exact writable q (List.mem_cons_of_mem _ hit)
    have remAlign : m.spAligned = true := by
      unfold Arm64.State.spAligned at *
      rw [frame.stack]
      exact align
    have columnsAgree : tail.map (fun q => columnValue m q.2) =
        tail.map (fun q => columnValue s q.2) := by
      apply List.map_congr_left
      intro q hit
      exact columnValue_frame frame (remSafe q hit).2
    have rest := ih m remSafe less remAlign remWrite
    dsimp only at rest
    rw [columnsAgree, carry] at rest
    obtain ⟨result, resultBound, keeps, memory⟩ := rest
    simp only [columnInstructions, List.flatMap_cons, run_append, List.map_cons, normalized, writeColumns]
    refine ⟨result, resultBound, frame.trans keeps, ?_⟩
    change (runDecoded (columnInstructions tail) m).mem = _
    rw [memory, store, frame.stack]

end Crypto.X25519.Mul.Standard.ARM64
