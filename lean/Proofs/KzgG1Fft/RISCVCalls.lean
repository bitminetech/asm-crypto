import Proofs.KzgG1Fft.RISCVArgs

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute Op)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

def receiver (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta op)

def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 4)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

theorem Prepared.positioned {c : Site} {base : Address} {s t : CPU}
    (h : Prepared c s t) (pc : s.pc = base + BitVec.ofNat 64 (startPC c)) :
    t.pc = base + BitVec.ofNat 64 (site c) := by
  rw [h.2.2.2.1,pc,BitVec.add_assoc,← BitVec.ofNat_add,position]

def entered (c : Site) (u : CPU) := execute [linkedCall (delta c) (site c)] u

theorem invoke (c : Site) (s : CPU) :
    execute (arguments c ++ callCode c) s = entered c (execute (arguments c) s) := by
  rw [execute,List.foldl_append,call_bytes]
  rfl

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

end Crypto.Kzg.G1Fft.RISCV64
