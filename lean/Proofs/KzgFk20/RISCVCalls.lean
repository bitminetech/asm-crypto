import Proofs.KzgFk20.RISCVDispatch
import Proofs.KzgFk20.Site

namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute Op)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

def site : Site → Nat
  | .extended => 50
  | .linear => 140
  | .roots => 288
  | .fft => 314
  | .reversal => 336
  | .compress => 362

def delta : Site → Int
  | .extended => Image.riscvExtendedDelta
  | .linear => Image.riscvLincombDelta
  | .roots => Image.riscvRootsDelta
  | .fft => Image.riscvFftDelta
  | .reversal => Image.riscvReversalDelta
  | .compress => Image.riscvCompressDelta

def receiver (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta op)

def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 4)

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


variable {s t : CPU}

def jumpTrace (op : Site) (s : CPU) : Events :=
  Crypto.X25519.Invert.RISCV64.observations [linkedCall (delta op) (site op)] s

theorem jump_public (op : Site) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    jumpTrace op s = jumpTrace op t := by
  change [[Crypto.RISCV64.Access.fetch s.pc 4]] = [[Crypto.RISCV64.Access.fetch t.pc 4]]
  rw [pc]

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem jump_ok (op : Site) :
    Crypto.RISCV64.Linked.checkFragment referenceImages () (site op) [linkedCall (delta op) (site op)] = true := by
  cases op
  · rw [site,delta,← extendedCall_bytes];exact fragments.extendedCallOK
  · rw [site,delta,← linearCall_bytes];exact fragments.linearCallOK
  · rw [site,delta,← rootsCall_bytes];exact fragments.rootsCallOK
  · rw [site,delta,← fftCall_bytes];exact fragments.fftCallOK
  · rw [site,delta,← reversalCall_bytes];exact fragments.reversalCallOK
  · rw [site,delta,← compressCall_bytes];exact fragments.compressCallOK

theorem Ready.jump_path (a : w.Ready b s) (h : Held w.req w.frame s)
    (pc : s.pc = w.base + word (site op)) :
    w.Parent b s (jumpTrace op s) (entered op s) := by
  exact a.path (jump_ok op) pc ⟨rfl,trivial⟩

#print axioms Ready.jump_path

end Session

end Crypto.Kzg.Fk20.RISCV64
