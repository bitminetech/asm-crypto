import Proofs.BlsMillerLoop.RISCVPointCall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def routeOps : List Op := [scalar (.addi 10 23 288) 4,scalar (.branch .ne 25 0 16) 4]
def mergeOps : List Op := [scalar (.jump 14) 2]
def Mode (add : Bool) (s : CPU) := s.reg 25 = if add then 1#64 else 0#64
def routed (s : CPU) := execute routeOps s
def merged (add : Bool) (s : CPU) := if add then s else execute mergeOps s
def mergeTrace (add : Bool) (s : CPU) : Trace := if add then [] else observations mergeOps s

theorem route_checked : checkFragment 248 routeOps = true := by decide +kernel
theorem merge_checked : checkFragment 266 mergeOps = true := by decide +kernel

theorem route_public (pc : s.pc = t.pc) : observations routeOps s = observations routeOps t := by
  simp (config := {decide := true}) [routeOps,observations,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Instruction.step,CPU.advance,CPU.put,pc]

theorem merge_public (pc : s.pc = t.pc) : mergeTrace add s = mergeTrace add t := by
  cases add
  · simp [mergeTrace,mergeOps,observations,Op.accesses,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]
  · rfl

theorem Active.route (a : Active start b k s) (row : OnRow b i s)
    (p : s.pc = start.pc + 248#64) (mode : Mode add s) :
    Path start s (observations routeOps s) (routed s) ∧ Active start b k (routed s) ∧
    Carried s (routed s) ∧ memory (routed s) = memory s ∧
    (routed s).pc = start.pc + BitVec.ofNat 64 (pointSite add).beginAt ∧
    (routed s).reg 10 = b.row i + 288#64 := by
  have path : Path start s (observations routeOps s) (routed s) :=
    .wrapper (fragment_observations route_checked p a.placed.wrapper ⟨rfl,rfl,trivial⟩)
  let u := (s.advance 4).put 10 (s.reg 23 + 288#64)
  have val : u.reg 25#5 = s.reg 25#5 := by simp [u,CPU.reg,CPU.put,CPU.advance]
  have shape : routed s = if add then {u with pc := u.pc + 16#64} else u.advance 4 := by
    change (scalar (.branch .ne 25 0 16) 4).step ((scalar (.addi 10 23 288) 4).step s) = _
    have first : (scalar (.addi 10 23 288) 4).step s = u := by
      simp [scalar_step,Instruction.step,u]
    rw [first]
    change s.reg 25#5 = if add then 1#64 else 0#64 at mode
    cases add <;> simp (config := {decide := true}) [scalar_step,Instruction.step,Branch.taken,val,mode,show u.reg 0#5 = 0#64 from reg_zero u]
  refine ⟨path,a.advance path ?_,?_⟩
  all_goals rw [shape]
  all_goals cases add <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals first | refine ⟨?_,rfl,?_,?_⟩ | skip
  all_goals first | apply Carried.mk | skip
  all_goals simp (config := {decide := true}) [u,CPU.advance,CPU.put,CPU.reg,p,BitVec.add_assoc,
    pointSite,Site.beginAt,show s.regs[23] = b.row i from row.position]

theorem Active.merge (a : Active start b k s) (p : s.pc = (pointSite add).linkValue start.pc) :
    Path start s (mergeTrace add s) (merged add s) ∧ Active start b k (merged add s) ∧
    Carried s (merged add s) ∧ memory (merged add s) = memory s ∧
    (merged add s).pc = start.pc + BitVec.ofNat 64 (lineSite add).beginAt := by
  cases add
  · have pos : s.pc = start.pc + 266#64 := p
    have path : Path start s (mergeTrace false s) (merged false s) :=
      .wrapper (fragment_observations merge_checked pos a.placed.wrapper ⟨rfl,trivial⟩)
    refine ⟨path,a.advance path ?_,?_,rfl,?_⟩
    all_goals first | apply Carried.mk | skip
    all_goals simp (config := {decide := true}) [merged,mergeOps,execute,scalar_step,Instruction.step,
      CPU.reg,pos,BitVec.add_assoc,lineSite,Site.beginAt]
  · exact ⟨.nil _,a,by constructor <;> rfl,rfl,p⟩

#print axioms route_checked
#print axioms merge_checked
#print axioms route_public
#print axioms merge_public
#print axioms Active.route
#print axioms Active.merge

end Crypto.BlsMillerLoop.RISCV64
