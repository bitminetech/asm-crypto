import Proofs.KzgBatchInverse.RISCVCopyTrace
import Proofs.KzgProofImpl.RISCVInspect
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

def inspectEvents (s : CPU) := observations scan s
abbrev scanAt := tickBack true
def scanChoice (b : Bool) : Nat := if b then 194 else startPC .scale
def matchAt (r : Request) (m : Arm64.Memory) (j : Nat) := residue m (slot r.denom j).base = 0
def matched (s : CPU) := denBits s == 0#64

structure Inspected (c : Context) (s t : CPU) (i : Nat) (b : Bool) (es : List (List Access)) : Prop where
  path : c.Path s es t
  stable : view t = view s
  after : AtIndex c t i (scanChoice b)
  extra : t.reg 24#5 = BitVec.ofNat 64 (32 * i)
  test : b = true ↔ matchAt c.req (view s) i

theorem AtIndex.root (h : AtIndex c s i scanAt) : denominator s = (slot c.req.denom i).base := by
  rw [denominator,h.indexEq,h.running.regs.work,scaled]
  rfl

theorem AtIndex.matching (h : AtIndex c s i scanAt) :
    matched s = true ↔ matchAt c.req (view s) i := by
  rw [matched,beq_iff_eq,denBits,h.root,BatchInverse.combined_zero]
  rfl

theorem AtIndex.access (h : AtIndex c s i scanAt) (hi : i < 4096) :
    ∀ j < 4, (Access.read (denominator s + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  rw [h.root]
  exact h.running.active.ready.readable (denBlock h.running.active.ready.layout hi)

open Crypto.X25519.Invert.RISCV64 (dataGrants_append scalar)
open Crypto.Kzg.BatchInverse.RISCV64 (trace_cat)
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

open Crypto.X25519.Invert.RISCV64 (Op DataGrants)

private theorem scan_extend {front back : List Op} {off : Nat}
    (a : Ready c s) (ok : Crypto.RISCV64.Linked.checkFragment referenceImages () off back = true)
    (path : Replay (imagesAt c.entry) s (observations front s) (execute front s))
    (pc : (execute front s).pc = c.base + BitVec.ofNat 64 off)
    (grants : DataGrants back (execute front s)) :
    Replay (imagesAt c.entry) s (observations (front ++ back) s) (execute (front ++ back) s) := by
  have code := path.keeps_code a.main
  have rights : CodeGrants Image.riscvInstructions c.base (execute front s) :=
    ⟨a.exec.align,(exec_of_perm path.keeps_permissions _ _).trans a.exec.executable⟩
  have p := fragment_replay (fragment c.entry _ _ ok) pc code rights grants
  rw [trace_cat,show execute (front ++ back) s = execute back (execute front s) by
    simp only [execute,List.foldl_append]]
  exact path.append p

theorem scan_path (h : AtIndex c s i scanAt) (hi : i < 4096) :
    c.Path s (inspectEvents s) (inspected s) := by
  have a := h.running.active.ready
  have grants := inspect_grants s (h.access hi)
  simp only [scan,dataGrants_append] at grants
  obtain ⟨⟨⟨⟨⟨g₀,g₁⟩,g₂⟩,g₃⟩,g₄⟩,g₅⟩ := grants
  have p₀ := fragment_replay (fragment c.entry _ _ fragments.probeStartOK) h.pc a.main a.exec g₀
  have at₁ : (execute (probeStart) s).pc = c.base + 174#64 := by
    rw [probeStart_bytes]
    simp (config := {decide := true,maxSteps := 1000000}) [probeStartOps,probeWordOps,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken,CPU.reg,CPU.put,CPU.advance,h.pc,scanAt,tickBack,BitVec.add_assoc]
  have p₁ := scan_extend a fragments.probeWordOK p₀ at₁ g₁
  have at₂ : (execute (probeStart ++ probeWord) s).pc = c.base + 174#64 := by
    rw [probeStart_bytes,probeWord_bytes]
    simp (config := {decide := true,maxSteps := 1000000}) [probeStartOps,probeWordOps,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken,CPU.reg,CPU.put,CPU.advance,h.pc,scanAt,tickBack,BitVec.add_assoc]
  have p₂ := scan_extend a fragments.probeWordOK p₁ at₂ g₂
  have at₃ : (execute (probeStart ++ probeWord ++ probeWord) s).pc = c.base + 174#64 := by
    rw [probeStart_bytes,probeWord_bytes]
    simp (config := {decide := true,maxSteps := 1000000}) [probeStartOps,probeWordOps,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken,CPU.reg,CPU.put,CPU.advance,h.pc,scanAt,tickBack,BitVec.add_assoc]
  have p₃ := scan_extend a fragments.probeWordOK p₂ at₃ g₃
  have at₄ : (execute (probeStart ++ probeWord ++ probeWord ++ probeWord) s).pc = c.base + 174#64 := by
    rw [probeStart_bytes,probeWord_bytes]
    simp (config := {decide := true,maxSteps := 1000000}) [probeStartOps,probeWordOps,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken,CPU.reg,CPU.put,CPU.advance,h.pc,scanAt,tickBack,BitVec.add_assoc]
  have p₄ := scan_extend a fragments.probeWordOK p₃ at₄ g₄
  have at₅ : (execute (probeStart ++ probeWord ++ probeWord ++ probeWord ++ probeWord) s).pc = c.base + 190#64 := by
    rw [probeStart_bytes,probeWord_bytes]
    simp (config := {decide := true,maxSteps := 1000000}) [probeStartOps,probeWordOps,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken,CPU.reg,CPU.put,CPU.advance,h.pc,scanAt,tickBack,BitVec.add_assoc]
  have p₅ := scan_extend a fragments.probeOK p₄ at₅ g₅
  exact embed_main p₅

theorem inspect_checked (h : AtIndex c s i scanAt) (hi : i < 4096) :
    Inspected c s (inspected s) i (matched s) (inspectEvents s) := by
  have a := h.running.active.ready
  have r := h.running.regs
  have root := h.access hi
  obtain ⟨sp,s₀,s₁,s₂,s₃,s₄,s₅,idx,off,mem,pc⟩ := inspect_data s
  have path := scan_path h hi
  have regs : Registers c.entry (inspected s) :=
    ⟨sp.trans r.stack,s₀.trans r.settings,s₁.trans r.poly,s₂.trans r.z,s₃.trans r.work,s₄.trans r.proof,s₅.trans r.y⟩
  refine ⟨path,mem,⟨⟨h.running.active.same path mem,regs⟩,?_,idx.trans h.indexEq⟩,
    by rw [off,h.indexEq,scaled],h.matching⟩
  rw [pc,h.pc,BitVec.add_assoc,scanChoice,matched]
  simp only [beq_iff_eq]
  split <;> rfl

theorem inspect_pair (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt) (same : Public c d)
    (hi : i < 4096) (eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i) :
    ∃ u v b es, Inspected c s u i b es ∧ Inspected d t v i b es ∧ es.length ≤ 30 := by
  have test : matched s = matched t := Bool.eq_iff_iff.mpr (h.matching.trans (eq.trans g.matching.symm))
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have addr : denominator s = denominator t := by rw [h.root,g.root,same.req]
  have pub : inspectEvents s = inspectEvents t ∧ (inspectEvents s).length ≤ 30 := by
    exact inspect_public s t pc
      (h.running.regs.work.trans ((congrArg Request.work same.req).trans g.running.regs.work.symm))
      (h.indexEq.trans g.indexEq.symm)
  refine ⟨_,inspected t,_,_,inspect_checked h hi,?_,pub.2⟩
  rw [pub.1,test]
  exact inspect_checked g hi

end Crypto.Kzg.ProofImpl.RISCV64
