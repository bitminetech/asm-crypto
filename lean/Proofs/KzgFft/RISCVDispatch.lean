import Proofs.KzgFft.RISCVOpening

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)
def reverseJump (s : CPU) := Crypto.X25519.Invert.RISCV64.execute [linkedCall Image.riscvReversalDelta 48] s
def reverseEvents (s : CPU) := observations reversalCall s

def atReversal (c : Context) := reverseJump (captured c)
def prefixEvents (c : Context) := entryEvents c ++ reverseEvents (captured c)

structure Dispatched (c : Context) (s : CPU) : Prop where
  opened : Opened c
  path : c.Path c.entry (prefixEvents c) s
  active : Active c s
  away : Outside c.frame.area (view c.entry) (view s)
  pc : s.pc = reversalBase c.base
  stack : s.reg 2#5 = c.frame.low
  ret : s.reg 1#5 = c.base + 52#64
  live : Live s
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = BitVec.ofNat 64 c.req.n
  roots : s.reg 19#5 = c.req.table
  flag : s.reg 20#5 = if c.req.inverse then 1#64 else 0#64
  state : s.reg 10#5 = c.req.vals
  count : s.reg 11#5 = c.req.count
  stride : s.reg 12#5 = strideAt c

theorem jump_result (c : Context) (u : CPU) (pc : u.pc = c.base + 48#64) :
    let t := reverseJump u

    t.pc = reversalBase c.base ∧ t.reg 1#5 = c.base + 52#64 ∧ t.mem = u.mem ∧
    ∀ i : BitVec 5, i ≠ 1#5 → t.reg i = u.reg i := by
  have h := call_effect u c.base Image.riscvReversalDelta 48 pc
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.2,?_⟩
  intro i ne
  have distinct : 1 ≠ i.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)
  simp [reverseJump,linkedCall,Crypto.X25519.Invert.RISCV64.execute,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,CPU.put,CPU.advance,CPU.reg,Vector.getElem_set,distinct]

theorem Opened.dispatch (a : Opened c) : Dispatched c (atReversal c) := by
  have h := a.running
  have r := h.active.ready
  have i := a.init
  obtain ⟨pc,ret,mem,regs⟩ := jump_result c _ i.pc
  have path : c.Path (captured c) (reverseEvents (captured c)) (atReversal c) := by
    unfold atReversal reverseJump reverseEvents
    have check := fragments.reversalCallOK
    rw [reversalCall_bytes] at check ⊢
    exact Linked.fragment_replay (main_checked c.base check) i.pc r.code r.exec ⟨rfl,trivial⟩
  have active := h.active.same path mem
  have out : Outside c.frame.area (view c.entry) (view (atReversal c)) := by
    unfold view atReversal
    rw [mem]
    exact a.away
  exact ⟨a,a.path.append path,active,out,pc,(regs 2#5 (by decide)).trans i.stack,ret,True.intro,
    (regs 9#5 (by decide)).trans h.regs.vals,
    (regs 18#5 (by decide)).trans h.regs.size,
    (regs 19#5 (by decide)).trans h.regs.roots,
    (regs 20#5 (by decide)).trans h.regs.flag,
    (regs 10#5 (by decide)).trans i.state,
    (regs 11#5 (by decide)).trans i.count,
    (regs 12#5 (by decide)).trans i.stride⟩

#print axioms Opened.dispatch
end Crypto.Kzg.Fft.RISCV64
