import Proofs.P256PublicKey.X86SerializeStoreGrants

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted readWord writeWord)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

private theorem tag_grant {a : Authority} (t : Cpu)
    (grant : DataPermitted a ⟨true, t.regs.get .rbp, 1⟩) : DataGrants a [tagInstruction] t := by
  refine ⟨⟨[⟨true, t.regs.get .rbp, 1⟩], ?_, ?_⟩, trivial⟩
  · simp [tagInstruction, observes, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  · intro acc member
    have same : acc = ⟨true, t.regs.get .rbp, 1⟩ := List.mem_singleton.mp member
    subst acc
    exact grant

theorem serializer_grants {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rsi)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) : DataGrants a serializeCode t := by
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := by rw [tagged, tag]; exact live
  have tagStack : (tagged t).regs.get .rsp = t.regs.get .rsp := by rw [tagged, tag]
  have tagPtr : (tagged t).regs.get .rbp = s.regs.get .rsi := by rw [tagged, tag]; exact ptr
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rsi := xLoad.output.trans tagPtr
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have xStoreLive : (emittedX t).ms = none := xStore.live.trans xLive
  have xStack : (emittedX t).regs.get .rsp = t.regs.get .rsp := xStore.stack.trans (xLoad.stack.trans tagStack)
  have yLoad := coordinate_loaded (emittedX t) 256 xStoreLive
  have yLive : (loadedY t).ms = none := yLoad.live.trans xStoreLive
  have yPtr : (loadedY t).regs.get .rbp = s.regs.get .rsi := yLoad.output.trans (xStore.output.trans xPtr)
  have tg : DataGrants a [tagInstruction] t := by
    apply tag_grant
    rw [ptr]
    simpa [output, writeWord] using permits_write c.outputWrite 0 1 (by change 1 ≤ 65; decide)
  have xg : DataGrants a (coordinateSource 224) (tagged t) := by
    apply coordinate_source_grants _ _ tagLive
    intro i hi
    rw [tagStack, stack]
    have addr : s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (224 + 8 * i) =
        (frame s).base + BitVec.ofNat 64 (1144 + 8 * i) := by
      change s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (224 + 8 * i) =
        s.regs.get .rsp - 1264#64 + BitVec.ofNat 64 (1144 + 8 * i)
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact permits_read c.stackRead _ _ (by change 1144 + 8 * i + 8 ≤ 1264; omega)
  have yg : DataGrants a (coordinateSource 256) (emittedX t) := by
    apply coordinate_source_grants _ _ xStoreLive
    intro i hi
    rw [xStack, stack]
    have addr : s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (256 + 8 * i) =
        (frame s).base + BitVec.ofNat 64 (1176 + 8 * i) := by
      change s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (256 + 8 * i) =
        s.regs.get .rsp - 1264#64 + BitVec.ofNat 64 (1176 + 8 * i)
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact permits_read c.stackRead _ _ (by change 1176 + 8 * i + 8 ≤ 1264; omega)
  have xw : DataGrants a (coordinateOutput 1) (loadedX t) := by
    apply coordinate_output_grants _ _ xLive
    intro i hi
    rw [xPtr]
    exact permits_write c.outputWrite _ _ (by change 1 + 8 * i + 8 ≤ 65; omega)
  have yw : DataGrants a (coordinateOutput 33) (loadedY t) := by
    apply coordinate_output_grants _ _ yLive
    intro i hi
    rw [yPtr]
    exact permits_write c.outputWrite _ _ (by change 33 + 8 * i + 8 ≤ 65; omega)
  have statusGrant (u : Cpu) : DataGrants a [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] u :=
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  unfold serializeCode
  simp only [data_grants_append, Crypto.Poly1305.X86_64.execute_append]
  change (((((DataGrants a [tagInstruction] t ∧ DataGrants a (coordinateSource 224) (tagged t)) ∧
    DataGrants a (coordinateOutput 1) (loadedX t)) ∧ DataGrants a (coordinateSource 256) (emittedX t)) ∧
    DataGrants a (coordinateOutput 33) (loadedY t)) ∧ _)
  exact ⟨⟨⟨⟨⟨tg, xg⟩, xw⟩, yg⟩, yw⟩, statusGrant _⟩

theorem serializer_replay {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    {events : List Crypto.X86_64.Event} (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true) (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (affine : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint)
    (path : LinkedReplay (family base) a s events out) :
    LinkedReplay (family base) a out (parentTrace serializeCode out) (serialized out) := by
  obtain ⟨pc, sp, live, ptr, _, _⟩ := affine_ready c place yes mul inv affine
  have rights := c.executable .main
  have loaded := path.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have check : checkFragment 301 serializeCode = true := by decide +kernel
  have reached : out.rip = base + BitVec.ofNat 64 301 := by simpa [Child.site, PublicKeyImage.X86_64.affineSite] using pc
  have doneLive := (serialized_state out live).2.2.2.2.2
  have replay := fragment_replay check reached loaded rights (serializer_grants c live ptr sp) (serialize_shape out ▸ doneLive)
  rwa [serialize_shape] at replay

end Crypto.P256.PublicKey.X86_64
