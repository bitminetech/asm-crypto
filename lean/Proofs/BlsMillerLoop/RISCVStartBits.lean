import Proofs.BlsMillerLoop.RISCVFirstBit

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
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

def bits (s : Crypto.RISCV64.CPU) := execute setupBits s
def bitEvents (s : Crypto.RISCV64.CPU) := observations setupBits s

theorem bit_length (s : Crypto.RISCV64.CPU) : (bitEvents s).length = 4 := rfl

theorem bit_events (base : Word) (s : CPU) (pc : s.pc = base + 184#64) :
    bitEvents s = [[.fetch (base+184#64) 4],[.fetch (base+188#64) 4],
      [.fetch (base+192#64) 4,.read (xAddr base) .double],[.fetch (base+196#64) 4]] := by
  simp (config := {decide := true}) [bitEvents,setupBits,locate,observations,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,pc]
  rfl

theorem bit_grants (base : Word) (s : CPU) (pc : s.pc = base + 184#64)
    (read : (Crypto.RISCV64.Access.read (xAddr base) .double).permitted s.mem = true) :
    DataGrants setupBits s := by
  refine ⟨rfl,rfl,?_,rfl,trivial⟩
  let u := execute (locate 5 (riscvXDelta-184)) s
  have ptr : u.reg 5 + 0#64 = xAddr base := by
    simp (config := {decide := true}) [u,locate,execute,Instruction.step,CPU.reg,CPU.advance,CPU.put,
      pc,BitVec.add_assoc]
    rfl
  change (Crypto.RISCV64.Access.read (u.reg 5 + 0#64) .double).permitted s.mem && true = true
  rw [ptr,read]
  rfl

theorem Initialized.begin (g : Initialized start b k xs s)
    (value : s.mem.read64 (xAddr start.pc) = parameter)
    (read : (Crypto.RISCV64.Access.read (xAddr start.pc) .double).permitted s.mem = true) :
    Path start s (bitEvents s) (bits s) ∧ FirstBit start.pc s (bits s) ∧
    Active start b k (bits s) ∧ Holds b (memory (bits s)) (BlsMillerLoop.start xs) := by
  have h := g.active
  have f := first_bit start.pc s g.pos value
  have path : Path start s (bitEvents s) (bits s) :=
    .wrapper (fragment_observations bits_checked g.pos h.placed.wrapper (bit_grants _ _ g.pos read))
  have mem : memory (bits s) = memory s := f.mem
  refine ⟨path,f,h.advance path f.sp,?_⟩
  rw [mem]
  exact g.value

#print axioms bit_length
#print axioms bit_events
#print axioms bit_grants
#print axioms Initialized.begin

end Crypto.BlsMillerLoop.RISCV64
