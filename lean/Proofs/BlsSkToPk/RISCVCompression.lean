import Proofs.BlsG1Compress.RISCVEqual

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

local notation "AffineSail" => Crypto.BlsG1Affine.RISCV64.SailPath
def PhysicalCompression {base : Addr} {c : Caller base} (env : c.Environment) (events : List (List Access)) (out : CPU) (final : Machine) : Prop :=
  ∃ (e : Events) (m₁ m₂ m₃ m₄ m₅ m₆ : Machine) (s₁ s₂ s₃ s₄ s₅ s₆ : CPU),
    SailRun env.schedule 0 env.machine c.cpu e.head m₁ s₁ ∧
    AffineSail env.schedule (Callee.affine.base base) e.head.length m₁ s₁ e.affine m₂ s₂ ∧
    SailRun env.schedule (e.head.length + e.affine.length) m₂ s₂ e.callBytes m₃ s₃ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length) m₃ s₃ e.bytes m₄ s₄ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length) m₄ s₄ e.callSign m₅ s₅ ∧
    PolySailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length)
      m₅ s₅ e.sign m₆ s₆ ∧
    SailRun env.schedule (e.head.length + e.affine.length + e.callBytes.length + e.bytes.length + e.callSign.length + e.sign.length)
      m₆ s₆ e.tail final out ∧ StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧ events = e.all


theorem physical_compression {base : Addr} {c : Caller base} {env : c.Environment}
    {e : List (List Access)} {out : CPU} (p : AmbientSailExecution env e out) :
    ∃ n, PhysicalCompression env e out n ∧ StateAgrees n out ∧ SystemRegistersAgree env.machine n := by
  obtain ⟨parts,i,j,k,l,a,b,n,x,y,z,u,v,w,h1,h2,h3,h4,h5,h6,h7,agree,sys,eq⟩ := p
  exact ⟨n,⟨parts,i,j,k,l,a,b,x,y,z,u,v,w,h1,h2,h3,h4,h5,h6,h7,agree,sys,eq⟩,agree,sys⟩

end Crypto.BlsG1Compress.RISCV64
