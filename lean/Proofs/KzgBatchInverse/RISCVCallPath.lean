import Proofs.KzgBatchInverse.RISCVLaunch

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

def callEvents (k : Site) (s : CPU) :=
  observations (arguments k) s ++ observations [linkedCall (delta k) (site k)] (prepared k s)

private theorem args_ok (entry : CPU) (k : Site) :
    checkFragment (imagesAt entry) .main (startPC k) (arguments k) = true := by
  cases k with
  | forward => exact (fragments entry).forwardArgsOK
  | invert => exact (fragments entry).inverseArgsOK
  | output => exact (fragments entry).outputArgsOK
  | suffix => exact (fragments entry).suffixArgsOK

private theorem jump_ok (entry : CPU) (k : Site) : checkFragment (imagesAt entry) .main
    (site k) [linkedCall (delta k) (site k)] = true := by
  rw [← call_bytes]
  cases k with
  | forward => exact (fragments entry).forwardCallOK
  | invert => exact (fragments entry).inverseCallOK
  | output => exact (fragments entry).outputCallOK
  | suffix => exact (fragments entry).suffixCallOK

variable {c d : Context} {s t : CPU} {k : Site} {i : Nat}

theorem Cursor.invoke (h : Cursor c i (startPC k) s) :
    c.Path s (callEvents k s) (entered k s) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) := by
    have moved : (prepared k s).pc = s.pc + BitVec.ofNat 64 (argSize k) := by cases k <;> rfl
    rw [moved]
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add,position]
  have path : Replay (imagesAt c.entry) s (observations (arguments k) s) (prepared k s) := by
    rw [← prepare_effect]
    refine fragment_replay (args_ok c.entry k) h.pc h.ready.main h.ready.exec ?_
    rw [arg_bytes]
    cases k with
    | invert => exact ⟨rfl,rfl,trivial⟩
    | _ => exact ⟨rfl,rfl,rfl,trivial⟩
  exact embed_main (path.append (call_replay _ _ _ _ (jump_ok c.entry k)
    (path.keeps_code h.ready.main) (path.keeps_exec (r := Part.main) h.ready.exec) pc))

theorem Cursor.launch (h : Cursor c i (startPC k) s) :
    Launch c k i s (entered k s) :=
  ⟨h,entered_effect c.base k s h.pc,⟨_,h.invoke⟩⟩

end Crypto.Kzg.BatchInverse.RISCV64
