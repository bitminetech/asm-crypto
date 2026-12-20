import Proofs.BlsFastAggregateVerifyCached.RISCVVisit
import Proofs.BlsFastAggregateVerifyCached.RISCVTest
import Proofs.BlsFastAggregateVerifyCached.RISCVTestReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

structure Screened (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : CPU) (keys : KeyTable)
    (n : Nat) (c : Cache) (p : G1 Fp) (t : CPU) : Prop where
  pc : t.pc = if p.isInfinity then base+428#64 else base+414#64
  resident : Resident l msg a n 0 t
  data : SumState l (stack a) (memory a) keys c p (memory t)

theorem screen (pc : s.pc = base+386#64)
    (r : Resident l msg a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s))
    (z : Scan.Result s t) : Screened l msg base a keys n c point t := by
  have mem : memory t = memory s := by rw [memory,memory,z.mem]
  have site := z.pc
  rw [pc,r.sp] at site
  have inf := data.infinity
  unfold memory at inf
  rw [inf] at site
  have branch : t.pc = if point.isInfinity then base+428#64 else base+414#64 := by
    rw [site,BitVec.add_assoc]
    split <;> rfl
  obtain ⟨skey,scursor,scache,smessage,ssignature,swork,soutput,sremaining,sgp,stp⟩ := z.stable
  refine ⟨branch,⟨?_,z.sp.trans r.sp,?_,r.fixed.trans ?_⟩,?_⟩
  · exact ⟨skey.trans r.regs.key,
      scursor.trans r.regs.cursor,
      scache.trans r.regs.cache,
      smessage.trans r.regs.message,
      ssignature.trans r.regs.signature,
      swork.trans r.regs.work,
      soutput.trans r.regs.output,
      sremaining.trans r.regs.remaining⟩
  · rw [mem]; exact r.saved
  · exact ⟨sgp,stp⟩
  · rw [mem]; exact data

#print axioms screen

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
