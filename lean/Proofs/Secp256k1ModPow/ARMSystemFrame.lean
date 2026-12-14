import Proofs.Secp256k1ModPow.ARMExecution

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

def keepPlatformRegister (r : Nat) : Bool := r == 18

abbrev SystemFrame := RegisterFrame keepPlatformRegister

private theorem system_fields {s t : Arm64.State}
    (platform : t.readReg64 .x18 = s.readReg64 .x18) (vec : t.vregs = s.vregs)
    (status : t.fpsr = s.fpsr) (tp : t.tpidrEl0 = s.tpidrEl0) : SystemFrame s t := by
  refine ⟨?_, vec, status, tp⟩
  intro r kept
  have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst r
  exact platform

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9500000 in
private theorem product_frame (site : ProductSite) (s : Arm64.State) :
    SystemFrame s (site.result s) := by
  have prepare := decoded_register_frame keepPlatformRegister (prepare site.rightOffset) s
    (by cases site <;> decide +kernel)
  have call : SystemFrame (site.prepared s) (site.callee s) := by
    have direct (state : Arm64.State) (d : Word) :
        SystemFrame state (execute (.bl d) state) := by
      apply system_fields <;> rfl
    cases site <;> exact direct _ _
  have multiplier := decoded_register_frame keepPlatformRegister Crypto.Ed25519.ScalarMul.ARM64.code
    (site.callee s) (by decide +kernel)
  exact prepare.trans (call.trans multiplier)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6700000 in
private theorem gate_frame (s : Arm64.State) : SystemFrame s (branch s) := by
  let read := runDecoded (examineBit.take 2) s
  let checked := runDecoded examineBit s
  have firstPart : SystemFrame s read := decoded_register_frame keepPlatformRegister _ _ (by decide +kernel)
  have shift (state : Arm64.State) :
      SystemFrame state (execute (.dataProc2 .W64 .LSRV .x10 .x10 .x22) state) := by
    apply system_fields <;> rfl
  have shifted : SystemFrame read checked := shift read
  have gate : SystemFrame checked (branch s) := by
    change SystemFrame checked (execute (.tbz .W32 false .x10 0 24#64) checked)
    rw [Crypto.ARM64.Linked.test_bit_step]
    split <;> apply system_fields <;> rfl
  exact firstPart.trans (shifted.trans gate)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem cycle_frame (s : Arm64.State) : SystemFrame s (cycle s) := by
  let sq := savedSquare s
  have sqFrame : SystemFrame s sq := (product_frame .square s).trans
    (decoded_register_frame keepPlatformRegister saveSquare _ (by decide +kernel))
  have branch := gate_frame sq
  have productsFrame : SystemFrame s (products s) := by
    change SystemFrame s (if branchTaken sq then ProductSite.multiply.result (ARM64.branch sq) else ARM64.branch sq)
    split
    · exact sqFrame.trans (branch.trans (product_frame .multiply (ARM64.branch sq)))
    · exact sqFrame.trans branch
  exact productsFrame.trans (decoded_register_frame keepPlatformRegister latch (products s) (by decide +kernel))

private theorem rounds_frame (n : Nat) (s : Arm64.State) : SystemFrame s (runRounds n s) := by
  induction n generalizing s with
  | zero => exact .refl _ _
  | succ n ih => exact (cycle_frame s).trans (ih (cycle s))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem Invocation.system_frame {base : Word} (c : Invocation base) : SystemFrame c.cpu c.returned := by
  have head := decoded_register_frame keepPlatformRegister enter c.cpu (by decide +kernel)
  rw [c.entered_exact] at head
  exact head.trans ((rounds_frame 256 c.loopStart).trans
    (decoded_register_frame keepPlatformRegister leave c.loopEnd (by decide +kernel)))

end Crypto.Secp256k1.ModPow.ARM64
