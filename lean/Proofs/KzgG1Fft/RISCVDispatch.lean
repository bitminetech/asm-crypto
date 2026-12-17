import Proofs.KzgG1Fft.RISCVJoint
import Proofs.KzgG1Fft.Prelude

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Crypto.Kzg.BatchInverse (Outside write_of_perm exec_of_perm)
open Crypto.X25519.Invert.RISCV64 (Op)

variable {c : Context} {s t : CPU}

def reversalBase (base : Address) := base + BitVec.ofInt 64 Image.riscvReversalDelta

abbrev Fixed (c : Context) := Immutable c.req c.frame

theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  have perm := path.keeps_permissions
  refine ⟨h.layout,path.keeps_code h.code,⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)


structure Opened (c : Context) : Prop where
  init : Initialized c (captured c)
  path : c.Path c.entry (entryEvents c) (captured c)
  away : Outside c.frame.area (view c.entry) (view (captured c))
  inputs : c.req.Inputs (view c.entry)
  entry : Ready c c.entry

theorem Joint.opened (j : Joint) (b : Bool) : Opened (j.ctx b) := by
  obtain ⟨p,i,h⟩ := (j.ready b).reserve (j.alive b)
  exact ⟨i,p,h,j.inputs b,j.ready b⟩

open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)
def reverseJump (s : CPU) := Crypto.X25519.Invert.RISCV64.execute [linkedCall Image.riscvReversalDelta 44] s
def reverseEvents (s : CPU) := observations reversalCall s

def atReversal (c : Context) := reverseJump (captured c)
def prefixEvents (c : Context) := entryEvents c ++ reverseEvents (captured c)

structure Dispatched (c : Context) (s : CPU) : Prop where
  opened : Opened c
  path : c.Path c.entry (prefixEvents c) s
  ready : Ready c s
  saved : Saved c.entry s
  away : Outside c.frame.area (view c.entry) (view s)
  pc : s.pc = reversalBase c.base
  stack : s.reg 2#5 = c.frame.low
  ret : s.reg 1#5 = c.base + 48#64
  live : Live s
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = BitVec.ofNat 64 c.req.n
  roots : s.reg 19#5 = c.req.table
  state : s.reg 10#5 = c.req.vals
  count : s.reg 11#5 = c.req.count
  stride : s.reg 12#5 = strideAt c

theorem jump_result (c : Context) (u : CPU) (pc : u.pc = c.base + 44#64) :
    let t := reverseJump u

    t.pc = reversalBase c.base ∧ t.reg 1#5 = c.base + 48#64 ∧ t.mem = u.mem ∧
    ∀ i : BitVec 5, i ≠ 1#5 → t.reg i = u.reg i := by
  have h := call_effect u c.base Image.riscvReversalDelta 44 pc
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.2,?_⟩
  intro i ne
  have distinct : 1 ≠ i.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)
  simp [reverseJump,linkedCall,Crypto.X25519.Invert.RISCV64.execute,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,CPU.put,CPU.advance,CPU.reg,Vector.getElem_set,distinct]

theorem Opened.dispatch (a : Opened c) : Dispatched c (atReversal c) := by
  have r := a.entry.next a.path
  have i := a.init
  have size := i.size.trans ((r.layout.length_same a.entry.outside).trans a.inputs.size)
  obtain ⟨pc,ret,mem,regs⟩ := jump_result c _ i.pc
  have path : c.Path (captured c) (reverseEvents (captured c)) (atReversal c) := by
    unfold atReversal reverseJump reverseEvents
    have check := fragments.reversalCallOK
    rw [reversalCall_bytes] at check ⊢
    exact Crypto.RISCV64.Linked.fragment_replay (fragment c.base _ _ check) i.pc r.code r.exec ⟨rfl,trivial⟩
  have save : Saved c.entry (atReversal c) := by
    intro p _
    have eq : view (atReversal c) = savedMemory c.entry := by
      unfold atReversal view
      rw [mem]
      exact i.memory
    exact congrArg (fun m : Arm64.Memory => m.cells p) eq
  have out : Outside c.frame.area (view c.entry) (view (atReversal c)) := by
    unfold view atReversal
    rw [mem]
    exact a.away
  exact ⟨a,a.path.append path,r.next path,save,out,pc,(regs 2#5 (by decide)).trans i.stack,ret,True.intro,
    (regs 9#5 (by decide)).trans i.vals,
    (regs 18#5 (by decide)).trans size,
    (regs 19#5 (by decide)).trans i.roots,
    (regs 10#5 (by decide)).trans i.state,
    (regs 11#5 (by decide)).trans i.count,
    (regs 12#5 (by decide)).trans i.stride⟩

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).pc = (captured d).pc := by rw [a.init.pc,b.init.pc,same.base]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    rw [reverseEvents,reverseEvents,reversalCall_bytes]
    simp (config := {decide := true}) [observations,Op.accesses,Crypto.BlsG1Mul.Standard.RISCV64.linkedCall,
      Crypto.X25519.Invert.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]
  · exact Nat.add_le_add_right cost 1


#print axioms Opened.dispatch
#print axioms prefix_public

end Crypto.Kzg.G1Fft.RISCV64
