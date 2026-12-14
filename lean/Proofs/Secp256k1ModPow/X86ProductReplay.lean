import Proofs.Ed25519ScalarMul.X86Path
import Proofs.Secp256k1ModPow.X86Replay
import Proofs.Secp256k1ModPow.X86Iteration

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def ProductSite.trace (site : ProductSite) (s : Cpu) : List Event :=
  (publicEvents (prepare site.squares) s ++ [( (site.ready s).rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]) ++
    Crypto.P256.ModMul.X86_64.observe Crypto.Ed25519.ScalarMul.X86_64.code (site.callee s)

private theorem prepare_grants (site : ProductSite) (s : Cpu) (a : Authority) :
    DataGrants a (prepare site.squares) s := by
  cases site <;>
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5500000 in
theorem ProductSite.linked (site : ProductSite) {base : Val} {s : Cpu} {a : Authority}
    (vc : RoundCode base) (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (state : RoundReady s)
    (wrap : loaded instructions base s)
    (mul : loaded Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) s)
    (wr : CodeAuthority instructions base a)
    (mr : CodeAuthority Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) a)
    (slot : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩)
    (grants : Crypto.P256.ModMul.X86_64.CallGrants a (Crypto.Ed25519.ScalarMul.X86_64.reordered (site.callee s))) :
    LinkedReplay (familyAt base) a s (site.trace s) (site.out s) := by
  let direct := site.ready s
  let leaf := site.callee s
  let g := site.prepare_effect s live
  have enter := site.child_entry s base live pc vc.multiply
  have run := site.product_effect enter state (vc.return_site site pc)
  have targetPC : direct.rip = base + BitVec.ofNat 64 (site.offset + site.prepSize) := by
    rw [show direct.rip = _ from g.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ahead := fragment_replay site.preparation_checked pc wrap wr (prepare_grants site s a) g.live
  have directGrants : DataPermitted a ⟨true, direct.regs.get .rsp - 8#64, 8⟩ := by
    rw [g.stack]
    exact slot
  have transfer := site.call_trace targetPC (ahead.keeps_code wr wrap) wr g.live directGrants
  have bundled : LinkedReplay (familyAt base) a s
      (publicEvents (prepare site.squares) s ++ [(direct.rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]) leaf := by
    have callStack : direct.regs.get .rsp = s.regs.get .rsp := g.stack
    exact (congrArg (fun p => publicEvents (prepare site.squares) s ++
        [(direct.rip, site.call, [⟨true, p - 8#64, 8⟩])]) callStack) ▸ ahead.append transfer
  have atChild : leaf.rip = (base + BitVec.ofNat 64 multiplierOffset) + BitVec.ofNat 64 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using enter.bodyPC
  have checked := Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants _ _ enter.live (enter.inputs state) grants
  have context : Crypto.Poly1305.X86_64.CodeAuthority Crypto.Ed25519.ScalarMulImage.X86_64.instructions
      (base + BitVec.ofNat 64 multiplierOffset) a := ⟨mr.code, mr.separate⟩
  have childImage : loaded Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) leaf :=
    bundled.keeps_code mr mul
  obtain ⟨events, result⟩ := Crypto.X86_64.LocalReplay.fragment_replay
    Crypto.Ed25519.ScalarMul.X86_64.image_checked atChild childImage context checked run.live
  have child := lift_product_replay result
  rw [result.observes] at child
  exact bundled.append child

end Crypto.Secp256k1.ModPow.X86_64
