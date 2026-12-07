import Proofs.P256PointAffine.X86EnterPower
import Proofs.P256PointAffine.X86FieldCalls
import Proofs.P256PointAffine.X86PowerInvocation

namespace Crypto.P256.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode)
open Crypto.P256.ModPow.X86_64 (lift_product_replay)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

private theorem sites (i : ProductIndex) :
    argumentOffset i + (((arguments (product i)).map Instr.len).sum) = callOffset i ∧
      callOffset i < 2^64 ∧ callOffset i + 5 ≤ Crypto.Keccak256.byteLength image := by
  exact (by decide +kernel : ∀ j : ProductIndex, argumentOffset j +
      (((arguments (product j)).map Instr.len).sum) = callOffset j ∧
      callOffset j < 2^64 ∧ callOffset j + 5 ≤ Crypto.Keccak256.byteLength image) i

private theorem args_grants (i : ProductIndex) (s : Cpu) (a : Authority) :
    Crypto.Poly1305.X86_64.DataGrants a (arguments (product i)) s := by
  have inRange : ∀ j : ProductIndex, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +kernel
  rcases inRange i with rfl | rfl | rfl | rfl
  all_goals exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def productEvents (i : ProductIndex) (s : Cpu) : List Event :=
  let args := execute (arguments (product i)) s
  (parentTrace (arguments (product i)) s ++
    [(args.rip, jump i, [⟨true, args.regs.get .rsp - 8#64, 8⟩])]) ++
      Crypto.P256.ModMul.X86_64.observe Crypto.P256.ModMul.X86_64.code (entered i s)

theorem linked_product {base : Val} {s : Cpu} {a : Authority} (i : ProductIndex)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (live : s.ms = none)
    (target : canonical (multiplyBase base) = true)
    (returnCanonical : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
    (parent : loaded image base s)
    (parentRights : CodeAuthority image base a)
    (child : loaded multiplyBytes (childBase base) s)
    (childRights : CodeAuthority multiplyBytes (childBase base) a)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (grants : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode .mul) (entered i s))
    (inputs : MultiplyInputs (entered i s)) :
    ∃ words, LinkedReplay (family base) a s (productEvents i s) (performed i s) ∧
      FieldEffect .mul (entered i s) (performed i s) words ∧
      (performed i s).rip = base + BitVec.ofNat 64 (linkOffset i) := by
  let args := execute (arguments (product i)) s
  have prep : Prepared (product i) s args := prepare _ _ live
  have pc : args.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, (sites i).1]
  obtain ⟨argEvents, head⟩ := path_replay (product_checked i).1 site parent ⟨parentRights.code, parentRights.separate⟩
    (args_grants i s a) prep.live
  have head' := parent_linked (base := base) head
  have atCall := head'.keeps_code parentRights parent
  have callSlot : ∀ p, DataByte ⟨true, args.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
    rw [prep.stack]
    exact slot
  have branch := linked_call pc prep.live (sites i).2.2 (sites i).2.1 (product_checked i).2 atCall parentRights callSlot
  have path : LinkedReplay (family base) a s _ (entered i s) := head'.append branch
  have nested : childBase base = multiplyBase base := (linked_multiplier base)
  have nestedCode : loaded fieldImage (base + BitVec.ofNat 64 multiplyOffset) (entered i s) := by
    have remains := path.keeps_code childRights child
    rw [nested] at remains
    exact remains
  have nestedRights : Crypto.Poly1305.X86_64.CodeAuthority fieldImage (base + BitVec.ofNat 64 multiplyOffset) a := by
    rw [nested] at childRights
    exact ⟨childRights.code, childRights.separate⟩
  obtain ⟨_, events, words, body, result, ret⟩ :=
    linked_field_call i site live target returnCanonical parent nestedCode nestedRights grants inputs
  have leaf : Crypto.P256.ModMul.X86_64.Replay (childBase base) a (entered i s)
      Crypto.P256.ModMul.X86_64.code events (performed i s) := nested.symm ▸ body
  have back := embed_power (lift_product_replay (base := powerBase base) leaf)
  have trace := path.append back
  rw [parent_trace_exact head, leaf.observes] at trace
  exact ⟨words, trace, result, ret⟩

end Crypto.P256.PointAffine.X86_64
