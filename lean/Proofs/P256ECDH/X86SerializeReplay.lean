import Proofs.P256ECDH.X86EncodedOutput
import Proofs.P256ECDH.X86SerializeStoreGrants

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted readWord writeWord)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem serializer_grants {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) : DataGrants a serializeCode t := by
  have load : CoordinateLoaded 224 t (loadedX t) := coordinate_loaded t 224 live
  have xPtr := load.output.trans ptr
  have xg : DataGrants a (coordinateSource 224) t := by
    apply coordinate_source_grants _ _ live
    intro i hi
    rw [stack]
    have addr : s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (224 + 8 * i) =
        (frame s).base + BitVec.ofNat 64 (1144 + 8 * i) := by
      change s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (224 + 8 * i) =
        s.regs.get .rsp - 1264#64 + BitVec.ofNat 64 (1144 + 8 * i)
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact permits_read c.stackRead _ _ (by change 1144 + 8 * i + 8 ≤ 1264; omega)
  have wg : DataGrants a (coordinateOutput 0) (loadedX t) := by
    apply coordinate_output_grants _ _ (load.live.trans live)
    intro i hi
    rw [xPtr]
    exact permits_write c.outputWrite _ _ (by change 0 + 8 * i + 8 ≤ 32; omega)
  have statusGrant (u : Cpu) : DataGrants a [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] u :=
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  unfold serializeCode
  simp only [data_grants_append,Crypto.Poly1305.X86_64.execute_append]
  exact ⟨⟨xg,wg⟩,statusGrant _⟩

theorem serializer_replay {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    {events : List Crypto.X86_64.Event} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true) (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint)
    (path : LinkedReplay (family base) a s events out) :
    LinkedReplay (family base) a out (parentTrace serializeCode out) (serialized out) := by
  obtain ⟨pc, sp, live, ptr, _, _⟩ := affine_ready c place yes mul inv affine
  have rights := c.executable .main
  have loaded := path.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have check : checkFragment 205 serializeCode = true := by decide +kernel
  have reached : out.rip = base + BitVec.ofNat 64 205 := by simpa [Child.site, ECDHImage.X86_64.affineSite] using pc
  have doneLive := (serialized_state out live).2.2.2.2.2
  have replay := fragment_replay check reached loaded rights (serializer_grants c live ptr sp) (serialize_shape out ▸ doneLive)
  rwa [serialize_shape] at replay

end Crypto.P256.ECDH.X86_64
