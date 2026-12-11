import Proofs.BlsFpFromBytes64.X86Observed
import Proofs.BlsFpFromBytes64.X86Initial
import Proofs.BlsFpFromBytes64.X86Fragments
import Proofs.Poly1305.X86MacStart

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants observe)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)

theorem grants_append {a : Authority} (first last : List Instr) (s : Cpu) :
    DataGrants a (first ++ last) s ↔ DataGrants a first s ∧ DataGrants a last (execute first s) := by
  induction first generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i rest ih =>
    change
      (_ ∧ DataGrants a (rest ++ last) (step i s)) ↔
        (_ ∧ DataGrants a rest (step i s)) ∧ DataGrants a last (execute rest (step i s))
    rw [ih, and_assoc]

private theorem adapt_push_grants (a : Authority) (slots : List (GPR × Nat)) (s : Cpu)
    (grant : Crypto.Poly1305.X86_64.DataGrants a (slots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s) :
    DataGrants a (slots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    exact ⟨grant.1, ih _ grant.2⟩

theorem capture_grants {base : Val} (c : Invocation profile base) : DataGrants c.authority capture c.cpu := by
  rw [capture, grants_append]
  refine ⟨adapt_push_grants _ _ _ (Crypto.Poly1305.X86_64.push_grants _ _ _ c.live ?_),
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩
  intro i fit j width _
  have room : i < 48 := fit
  let off := 264 - (i + 8)
  have valid : off + j < 264 := by dsimp [off]; omega
  have addr : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (stack c.cpu).base + BitVec.ofNat 64 (off + j) := by
    change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      c.cpu.regs.get .rsp - 264#64 + BitVec.ofNat 64 (off + j)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    dsimp [off]
    omega
  dsimp only
  rw [addr]
  exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ valid)

attribute [local irreducible] execute in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem capture_path {base : Val} (c : Invocation profile base) :
    ∃ events, LinkedReplay (family profile base) c.authority c.cpu events (captured c.cpu) ∧
      observe capture c.cpu = some events := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have after : (execute capture c.cpu).ms = none := by
    rw [capture_effect _ c.live]
    change (captured c.cpu).ms = none
    exact c.live
  obtain ⟨events, replay⟩ := wrapper_replay capture_checked pc (c.loaded .wrapper)
    (c.codeAuthority .wrapper) (capture_grants c) after
  rw [capture_effect _ c.live] at replay
  exact ⟨events, wrapper_family (p := profile) replay, replay_observes replay⟩

end Crypto.BlsFpFromBytes64.X86_64
