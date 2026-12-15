import Proofs.BlsSkToPk.ARMArgs
import Proofs.BlsSkToPk.Place

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion pairCode)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def prepared (s : State) := runDecoded mulArgs (oneDone (generatorDone s))

structure Prepared (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 164#64
  stack : t.sp = s.sp
  output : t.readReg64 .x20 = s.readReg64 .x20
  point : t.readReg64 .x0 = s.sp + 32#64
  scalar : t.readReg64 .x1 = s.sp
  result : t.readReg64 .x2 = s.sp + 176#64
  memory : t.mem = install s.mem (s.sp + 32#64) (base + 32128#64) (base + 31696#64)
  live : t.status = s.status

theorem prepare (s : State) (base : BitVec 64)
    (site : s.pc = base + 56#64)
    (c : Placement (s.sp) (base + 32128#64) (base + 31696#64))
    (xyGrant : WordGrants s.mem (base + 32128#64) (s.sp + 32#64) 12)
    (zGrant : WordGrants s.mem (base + 31696#64) (s.sp + 128#64) 6) :
    Prepared base s (prepared s) := by
  have h := c.part 32 96 (by decide) (by decide)
  have j := c.part 128 48 (by decide) (by decide)
  obtain ⟨m,st,l,next,kept⟩ := generator_done s base site c.generator h.1 xyGrant
    (fun p hit => c.awayGenerator p ⟨h.2 p hit.2,hit.1⟩)
  obtain ⟨m',st',l',next',kept'⟩ := one_done (generatorDone s) base next c.oneValid
    (by rw [st]; exact j.1) (by
      rw [m,st]
      intro i hi
      have g := zGrant i hi
      unfold copyWords
      exact ⟨writeWords_canRead _ _ _ _ _ _ g.1, by rw [writeWords_canWrite]; exact g.2⟩)
    (by rw [st]; exact fun p hit => c.awayOne p ⟨j.2 p hit.2,hit.1⟩)
  obtain ⟨point,scalar,result,saved,mem,stack,last,ok⟩ :=
    mulArgs_effect (oneDone (generatorDone s))
  have stack' := st'.trans st
  rw [next',BitVec.add_assoc] at last
  rw [stack'] at point scalar result
  unfold prepared
  refine ⟨last,stack.trans stack',saved.trans (kept'.trans kept),point,scalar,result,?_,ok.trans (l'.trans l)⟩
  rw [mem,m',m,st]
  simp only [install,BitVec.add_assoc]
  <;> rfl

end Crypto.BlsSkToPk.ARM64
