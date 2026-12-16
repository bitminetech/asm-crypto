import Proofs.KzgEvaluate.RISCVProbePath
namespace Crypto.Kzg.Evaluate.RISCV64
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

def rewindAt : Nat := 132
def scanDestination (i : Nat) := if i+1 < 4096 then scanAt else rewindAt
def skipEvents (s : CPU) := observations scanNext s
def skipRoot (s : CPU) := execute scanNext s

theorem skip_public (pc : s.pc = t.pc) :
    skipEvents s = skipEvents t ∧ (skipEvents s).length ≤ 5 := by
  simp (config := {decide := true}) [skipEvents,scanNext_bytes,scanNextOps,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

theorem skip_path (h : AtIndex c s i (scanChoice false)) :
    c.Path s (skipEvents s) (skipRoot s) := by
  have r := h.running.active.ready
  refine embed_main (fragment_replay (fragment _ _ _ fragments.scanNextOK) h.pc r.main r.exec ?_)
  change Crypto.X25519.Invert.RISCV64.DataGrants scanNext s
  rw [scanNext_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

variable {es : List (List Access)}

structure Skipped (c : Context) (s t : CPU) (i : Nat) (es : List (List Access)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t (i+1) (scanDestination i)


theorem skip_checked (h : AtIndex c s i (scanChoice false)) (hi : i < 4096) :
    Skipped c s (skipRoot s) i (skipEvents s) := by
  have run := h.running
  have r := run.regs
  have path := skip_path h
  have mem : (skipRoot s).mem = s.mem := by
    simp only [skipRoot,scanNext_effect] <;> rfl
  have active := run.active.same path mem
  have saved : Registers c.entry (skipRoot s) := by
    simp only [skipRoot,scanNext_effect]
    all_goals constructor <;> simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.roots | exact r.factors | exact r.inverse
  refine ⟨path,fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
    ⟨⟨active,saved⟩,?_,?_⟩⟩
  · simp only [skipRoot,scanNext_effect,h.indexEq,scanDestination,tick_test hi]
    all_goals split
    all_goals simp only [CPU.advance,CPU.put,h.pc,BitVec.add_assoc]
    all_goals rfl
  · simp only [skipRoot,scanNext_effect,h.indexEq,BitVec.ofNat_add] <;> simp [CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]

theorem skip_pair (h : AtIndex c s i (scanChoice false)) (g : AtIndex d t i (scanChoice false)) (same : Public c d)
    (hi : i < 4096) :
    ∃ u v es, Skipped c s u i es ∧ Skipped d t v i es ∧ es.length ≤ 5 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  obtain ⟨e,n⟩ := skip_public pc
  exact ⟨_,_,_,skip_checked h hi,by rw [e];exact skip_checked g hi,n⟩

end Crypto.Kzg.Evaluate.RISCV64
