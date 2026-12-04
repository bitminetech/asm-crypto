import Proofs.X25519.X86LinearPath
import Proofs.X25519.X86CallerBody
import Proofs.Poly1305.X86MacStart

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64
  (DataGrants data_grants_append callerEnter push_grants operationChecked operation_checked localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem lower_grants {a : Authority} {ops : List Instr} {s : Cpu} (grants : DataGrants a ops s) :
    OperandGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i more ih =>
    obtain ⟨⟨events, found, safe⟩, rest⟩ := grants
    exact ⟨⟨events, observed_site found, safe⟩, ih rest⟩

theorem Invocation.prologue_grants {base : Val} (c : Invocation base) :
    DataGrants c.authority saveFrame c.cpu := by
  rw [saveFrame, callerEnter, data_grants_append]
  refine ⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, fun _ empty => nomatch empty⟩, trivial⟩⟩
  intro i hi j hj _
  change i < 48 at hi
  let sp := c.cpu.regs.get .rsp
  have same : sp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (allocation c.cpu).base + BitVec.ofNat 64 (768 - i + j) := by
    change sp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      sp - 776#64 + BitVec.ofNat 64 (768 - i + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  change canonical (sp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j) = true ∧
    c.authority.writable (sp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j)
  rw [same]
  have allowed := c.stackRights _ (caller_region_contains_offset _ c.allocationValid (768 - i + j) (by change _ < 776; omega))
  exact ⟨allowed.1, allowed.2.2⟩

set_option maxRecDepth 8192 in
theorem Invocation.native_prologue {base : Val} (c : Invocation base) :
    NativeReplay base (scopeOf base c.cpu) c.authority c.cpu (straightEvents saveFrame c.cpu) (enter c.cpu) := by
  have h : saveFrame.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
  have positional : c.cpu.rip = base + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using c.entry
  have decoded : checkSetup 0 saveFrame = true := by decide +kernel
  exact run_linear positional (by decide +kernel) decoded c.images.top c.images.topRights c.imageScope.main
    (fun inst member =>
      have form := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h inst member)
      .standard (operation_checked form.1) form.2)
    (lower_grants c.prologue_grants) (entry_frame c.cpu c.live).2.2.2

end Crypto.X25519.Ladder.X86_64
