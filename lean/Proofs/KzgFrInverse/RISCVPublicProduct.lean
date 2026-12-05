import Proofs.KzgFrInverse.RISCVRoundProduct

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Kzg.FrMul.RISCV64 (initialRegisters public_trace)

theorem ProductSite.call_observations (site : ProductSite) (s : CPU) :
    observations site.callCode s =
      [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 6#64) 4]] := by
  cases site <;> simp [ProductSite.callCode, ProductSite.preparation, ProductSite.call,
    ProductSite.prepareOffset, ProductSite.rightOffset, observations, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.X25519.Invert.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.aesCall, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, BitVec.add_assoc] <;> rfl

theorem ProductSite.public_entered (site : ProductSite) {base : Addr} {s t : CPU}
    (pcS : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (pcT : t.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (stack : s.reg 2#5 = t.reg 2#5) : PublicFlow initialRegisters (site.entered s) (site.entered t) := by
  obtain ⟨dstS, leftS, rightS, targetS, linkS, _, spS⟩ := site.entry s (powerBase base) pcS
  obtain ⟨dstT, leftT, rightT, targetT, linkT, _, spT⟩ := site.entry t (powerBase base) pcT
  refine ⟨targetS.trans targetT.symm, ?_⟩
  intro r seen
  simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · exact linkS.trans ((congrArg (· + 10#64) (pcS.trans pcT.symm)).trans linkT.symm)
  · exact spS.trans (stack.trans spT.symm)
  · exact dstS.trans (stack.trans dstT.symm)
  · exact leftS.trans (stack.trans leftT.symm)
  · exact rightS.trans ((congrArg (· + site.rightOffset) stack).trans rightT.symm)

theorem ProductSite.events_public (site : ProductSite) {base : Addr} {s t : CPU}
    (pcS : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (pcT : t.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (stack : s.reg 2#5 = t.reg 2#5) : site.events s = site.events t := by
  unfold ProductSite.events
  rw [site.call_observations, site.call_observations, pcS, pcT, public_trace (site.public_entered pcS pcT stack)]

end Crypto.Kzg.FrInverse.RISCV64
