import Proofs.KzgG1Lincomb.Push
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute Op)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

def callCode : Site → List Op
  | .canonical => canonicalCall
  | .bucket => bucketCall
  | .running => runningCall
  | .sum => partialCall
  | .total => totalCall
  | .twice => twiceCall

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def entered (c : Site) (u : CPU) := execute [linkedCall (delta c) (site c)] u

theorem call_transfer (base : Address) (c : Site) (u : CPU)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.reg 1#5 = link base c ∧ t.mem = u.mem ∧
    ∀ i : BitVec 5, i ≠ 1#5 → t.reg i = u.reg i := by
  have h := call_effect u base (delta c) (site c) pc
  have eq : receiver base c = base + BitVec.ofInt 64 (delta c) := by cases c <;> rfl
  refine ⟨h.1.trans eq.symm,h.2.1,h.2.2.2.2.2.2,?_⟩
  intro i ne
  have distinct : 1 ≠ i.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)
  simp [entered,linkedCall,execute,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,CPU.put,CPU.advance,CPU.reg,Vector.getElem_set,distinct]

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (op : Site) :
    Crypto.RISCV64.Linked.checkFragment referenceImages () (site op) [linkedCall (delta op) (site op)] = true := by
  cases op
  all_goals rw [← call_bytes]
  · exact fragments.canonicalCallOK
  · exact fragments.bucketCallOK
  · exact fragments.runningCallOK
  · exact fragments.partialCallOK
  · exact fragments.totalCallOK
  · exact fragments.twiceCallOK

structure Permission (w : Session) : Prop where
  room : 8 ≤ w.frame.child

def jumpTrace (w : Session) (op : Site) (s : CPU) : Events := [[Access.fetch s.pc 4]]

theorem jump_public (h : w.Here b s (site op)) {b' : Bool} (k : w.Here b' t (site op)) :
    w.jumpTrace op s = w.jumpTrace op t := by
  rw [jumpTrace,jumpTrace,h.pc,k.pc]

theorem Here.jump_path (h : w.Here b s (site op)) (g : w.Permission) :
    w.Parent b s (w.jumpTrace op s) (entered op s) := by
  exact h.active.ready.path (jump_ok op) h.pc ⟨rfl,trivial⟩

structure Launch (w : Session) (b : Bool) (op : Site) (c : Cursor) (s u : CPU) : Prop where
  incoming : w.Incoming b op c u
  store : Outside w.frame.callee (view s) (view u)
  stack : u.reg 2#5 = s.reg 2#5
  result : u.reg 9#5 = s.reg 9#5
  points : u.reg 18#5 = s.reg 18#5
  count : u.reg 19#5 = s.reg 19#5
  buf : u.reg 20#5 = s.reg 20#5
  temp : u.reg 21#5 = s.reg 21#5
  cursor : u.reg 22#5 = s.reg 22#5
  win : u.reg 23#5 = s.reg 23#5
  ptr : u.reg 24#5 = s.reg 24#5
  saved : u.reg 25#5 = s.reg 25#5

theorem Here.launch (h : w.Here b s (site op)) (g : w.Permission)
    (hc : c.Valid w.req.n op) (par : Params w.req w.frame c op s)
    (input : ChildInputs w.req w.frame c (view s) op) :
    Launch w b op c s (entered op s) := by
  have path := h.jump_path g
  obtain ⟨pc,ret,m,regs⟩ := call_transfer w.base op s h.pc
  have active := h.active.same path m
  have store : Outside w.frame.callee (view s) (view (entered op s)) := by
    intro p hp;unfold view;rw [m]
  have sp := regs 2#5 (by decide)
  exact ⟨⟨active,hc,pc,sp.trans h.stack,ret,trivial,
    ⟨(regs 10#5 (by decide)).trans par.1,(regs 11#5 (by decide)).trans par.2.1,
      fun ok => (regs 12#5 (by decide)).trans (par.2.2 ok)⟩,
    (pass w.layout hc store).1 input⟩,store,sp,
    regs 9#5 (by decide),
    regs 18#5 (by decide),
    regs 19#5 (by decide),
    regs 20#5 (by decide),
    regs 21#5 (by decide),
    regs 22#5 (by decide),
    regs 23#5 (by decide),
    regs 24#5 (by decide),
    regs 25#5 (by decide)⟩

#print axioms Here.launch
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
