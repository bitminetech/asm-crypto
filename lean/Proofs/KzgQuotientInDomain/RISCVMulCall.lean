import Proofs.KzgQuotientInDomain.Triple
import Proofs.KzgBatchInverse.RISCVMul

namespace Crypto.Kzg.QuotientInDomain.RISCV64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch FieldCall residue disjoint_part)
open Crypto.Kzg.BatchInverse.RISCV64.Multiply (stack_effect effect)
open Crypto.Kzg.FrMul.RISCV64
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (loaded execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul (riscvInstructions riscvModulusOffset riscvFetchSuffix)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {r : Request} {f : Stack} {base : Address} {s : CPU}

structure Support (r : Request) (f : Stack) (base : Address) (s : CPU) : Prop where
  layout : Layout r f
  pc : s.pc = base
  stack : s.reg 2 = f.low
  room : 80 ≤ f.child
  link : (s.reg 1).toNat % 2 = 0
  code : loaded riscvInstructions base s
  extent : (codeRegion base).Valid
  align : base.toNat % 2 = 0
  exec : s.mem.canExec base (codeRegion base).bytes = true
  suffix : ∀ i : Fin 2, s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  codeAway : f.area.Disjoint (codeRegion base)
  poolAway : f.area.Disjoint (constantRegion s)
  pool : (constantRegion s).Valid
  poolAligned : (constantRegion s).base.toNat % 8 = 0
  poolRead : ∀ p, (constantRegion s).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress s) = modulusWords
  inverse : s.mem.read64 (poolAddress s + 32#64) = BitVec.ofNat 64 negInverse
  read : ∀ p, available r f p → s.mem.canRead p 1 = true
  codeFrozen : Frozen r (codeRegion base)
  poolFrozen : Frozen r (constantRegion s)
  write : ∀ p, f.area.Contains p ∨ r.writable p → s.mem.canWrite p 1 = true

abbrev ArgsAt (r : Request) (f : Stack) (s : CPU) :=
  Triple r f (leftRegion s) (rightRegion s) (resultRegion s)

variable (u : Support r f base s) (p : ArgsAt r f s)

theorem Support.scratch (h : Support r f base s) : Scratch f (stackRegion s) := by
  unfold stackRegion savedStack
  rw [h.stack]
  exact Scratch.slice h.layout.good (below := 80) (Nat.le_refl _) h.room

def call (u : Support r f base s) (p : ArgsAt r f s) (y : Fr)
    (hy : residue s.mem (rightRegion s).base = encodeValue y) : Invocation base := by
  have bound : residue s.mem (rightRegion s).base < modulus := hy.symm ▸ encoded_canonical y
  have g := u.layout.good
  have k := u.scratch
  refine ⟨s,u.pc,u.code,u.extent,u.align,u.exec,
    ⟨k.valid,p.z.valid,p.x.valid,p.y.valid,u.pool,p.z.avoid k,p.x.avoid k,p.y.avoid k,
      disjoint_part u.poolAway (k.area g)⟩,?_,by rw [u.stack];exact u.layout.stack,u.link,
    p.x.aligned,p.y.aligned,p.z.aligned,u.poolAligned,fun q h => u.read q (p.x.readable q h),
    fun q h => u.read q (p.y.readable q h),u.poolRead,fun q h => u.write q (p.z.writable q h).symm,
    fun q h => u.read q (.inr (k.area g q h)),fun q h => u.write q (.inl (k.area g q h)),
    u.constants,u.inverse,u.suffix,bound⟩
  intro q ex shared
  have inside := ex.elim (p.z.writable q) (fun h => Or.inr (k.area g q h))
  rcases shared with code | pool | left | right
  · exact inside.elim (fun h => u.codeFrozen q h code) (fun h => u.codeAway q ⟨h,code⟩)
  · exact inside.elim (fun h => u.poolFrozen q h pool) (fun h => u.poolAway q ⟨h,pool⟩)
  · exact ex.elim (fun h => p.first q ⟨h,left⟩) (fun h => p.x.avoid k q ⟨h,left⟩)
  · exact ex.elim (fun h => p.second q ⟨h,right⟩) (fun h => p.y.avoid k q ⟨h,right⟩)

include u p in
theorem writes (x y : Fr) (hx : residue s.mem (leftRegion s).base = encodeValue x)
    (hy : residue s.mem (rightRegion s).base = encodeValue y) :
    FieldCall f (resultRegion s) s.mem (execute program s).mem (x*y) :=
  FieldCall.build ((stack_effect (call u p y hy)).widen u.scratch.inside) (effect (call u p y hy) x y hx hy)

end Crypto.Kzg.QuotientInDomain.RISCV64.Multiply
