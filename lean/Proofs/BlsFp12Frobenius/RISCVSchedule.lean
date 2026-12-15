import Proofs.BlsFp12Frobenius.RISCVContext

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort

abbrev NegateScheduled (base : Addr) {scope : BorrowScope} (env : MemorySchedule scope.protected)
    (tick : Nat) (s : CPU) (events : List (List Access)) (out : CPU) :=
  Crypto.P256.ModAdd.RISCV64.Linked.Scheduled BlsFpNeg.StandardImage.riscvInstructions
    (negateSite base) env tick s events out

inductive ScheduledPath (base : Addr) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → CPU → List (List Observation) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledPath base env tick s [] s
  | wrapper {tick : Nat} {s mid out : CPU} {front rest : List (List Observation)}
      (images : Images base s.mem) (head : Scheduled riscvInstructions base env tick s front mid)
      (tail : ScheduledPath base env (tick + front.length) mid rest out) :
      ScheduledPath base env tick s (front ++ rest) out
  | negate {tick : Nat} {s mid out : CPU} {front : List (List Access)} {rest : List (List Observation)}
      (images : Images base s.mem) (head : NegateScheduled base env tick s front mid)
      (tail : ScheduledPath base env (tick + front.length) mid rest out) :
      ScheduledPath base env tick s (nativeEvents front ++ rest) out
  | multiply {tick : Nat} {start s mid out : CPU} {front : List (List Access)} {rest : List (List Observation)}
      (target : start.pc = multiplySite base) (head : BlsFp2MulStandard.RISCV64.ScheduledPath start env tick s front mid)
      (tail : ScheduledPath base env (tick + front.length) mid rest out) :
      ScheduledPath base env tick s (nativeEvents front ++ rest) out

private theorem multiply_addr {base : Addr} {start : CPU} (target : start.pc = multiplySite base)
    (j : BlsFp2MulStandard.RISCV64.Image) : j.addr start = (Image.multiply j).base base := by
  cases j <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr, Image.base, target]


/-- A caller may own a larger code image than the Frobenius callee. -/
structure CodeBorrow (base : Addr) (scope : BorrowScope) : Prop where
  held : ∀ im : Image, ∀ i < (im.region base).bytes, scope.protected (im.base base + BitVec.ofNat 64 i)
  immutable : ∀ im : Image, ∀ i < byteLength im.bytes, ¬scope.exclusive (im.base base + BitVec.ofNat 64 i)
  even : ∀ im : Image, (im.base base).toNat % 2 = 0

theorem Invocation.codeBorrow {base : Addr} (c : Invocation base) : CodeBorrow base (parameters base c.cpu) := by
  refine ⟨code_held c,?_,c.even⟩
  intro j n hn
  have held := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid j) n (by change _ < _ + 2; omega)
  rintro (out | stack)
  · exact c.outputCode j _ ⟨out,held⟩
  · exact c.stackCode j _ ⟨stack,held⟩

theorem Images.agreement {base : Addr} {scope : BorrowScope} (c : CodeBorrow base scope) {s t : CPU} (ready : Images base s.mem)
    (h : BorrowAgreement scope.protected s t) : Images base t.mem := by
  refine ⟨?_, ?_⟩
  · intro j n hr
    have fit : n < (j.region base).bytes := by change _ < _ + 2; omega
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (h.memory _ (c.held j n fit)).symm)).trans (ready.loaded j n hr)
  · intro j
    exact (canExec_cells_eq _ _ _ _ (fun i hi => h.memory _ (c.held j i hi))).symm.trans (ready.execute j)

private theorem multiply_placed {base : Addr} {scope : BorrowScope} (c : CodeBorrow base scope) {start s : CPU}
    (target : start.pc = multiplySite base) (images : Images base s.mem) : BlsFp2MulStandard.RISCV64.Placed start s := by
  constructor <;> intro j <;> rw [multiply_addr target j]
  · exact images.loaded (.multiply j)
  · exact images.execute (.multiply j)
  · exact c.even (.multiply j)

theorem Path.keeps_images {base : Addr} {scope : BorrowScope} (c : CodeBorrow base scope) {s t : CPU} {e : List (List Observation)}
    (run : Path base s e t) (mapping : Images base s.mem)
    (permission : ScopedPermissions scope s.mem) : Images base t.mem := by
  refine ⟨?_, ?_⟩
  · intro j n hn
    have away := c.immutable j n hn
    have unchanged := (run.frame permission).2 _ away
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (mapping.loaded j n hn)
  · intro j
    exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.permissions (·.x) _ _).trans (mapping.execute j)

set_option maxRecDepth 16000 in
theorem Path.scheduled {base : Addr} {scope : BorrowScope} (c : CodeBorrow base scope) {s t u : CPU} {events : List (List Observation)}
    (run : Path base s events t) (env : MemorySchedule scope.protected) (tick : Nat)
    (mapping : Images base s.mem) (permission : ScopedPermissions scope s.mem)
    (agreement : BorrowAgreement scope.protected s u) :
    ∃ out, ScheduledPath base env tick u events out ∧ BorrowAgreement scope.protected t out := by
  induction run generalizing u tick with
  | nil => exact ⟨u, .nil tick u, agreement⟩
  | @localStep s mid out front rest head tail ih =>
    obtain ⟨next, first, agrees⟩ := head.scheduled env tick agreement
      (fun e he o ho => Observation.within (head.rights permission e he o ho))
      (fun i hi => c.held .wrapper i (by change i < byteLength riscvInstructions + 2; omega))
    have headPath : Path base s front mid := by simpa only [List.append_nil] using Path.localStep head (.nil mid)
    have midImage := headPath.keeps_images c mapping permission
    obtain ⟨final, later, same⟩ := ih (tick + front.length) midImage (head.frame permission).1 agrees
    exact ⟨final, .wrapper (mapping.agreement c agreement) first later, same⟩
  | @negate s mid out front rest head tail ih =>
    obtain ⟨next, first, agrees⟩ := head.scheduled env tick agreement
      (fun e he a ha => within_scope (head.borrowed_accesses permission e he a ha))
      (fun i hi => c.held .negate i (by change i < byteLength BlsFpNeg.StandardImage.riscvInstructions + 2; omega))
    have headPath : Path base s (nativeEvents front) mid := by simpa only [List.append_nil] using Path.negate head (.nil mid)
    have midImage := headPath.keeps_images c mapping permission
    obtain ⟨final, later, same⟩ := ih (tick + front.length) midImage (replay_frames head permission).1 agrees
    exact ⟨final, .negate (mapping.agreement c agreement) first later, same⟩
  | @multiply s mid out front rest target head tail ih =>
    have held : BlsFp2MulStandard.RISCV64.HoldsImage s scope := by
      constructor
      intro j n fits
      rw [multiply_addr target j]
      exact c.held (.multiply j) n fits
    obtain ⟨next, first, agrees⟩ := head.scheduled env tick (multiply_placed c target mapping) held agreement
      (head.borrowed_accesses permission)
    have headPath : Path base s (nativeEvents front) mid := by simpa only [List.append_nil] using Path.multiply target head (.nil mid)
    have midImage := headPath.keeps_images c mapping permission
    obtain ⟨final, later, same⟩ := ih (tick + front.length) midImage (head.outer_frame permission).1 agrees
    exact ⟨final, .multiply target first later, same⟩

end Crypto.BlsFp12Frobenius.RISCV64
