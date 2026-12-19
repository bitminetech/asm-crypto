import Proofs.Secp256k1Sign.RISCVExitAccess
import Proofs.Secp256k1Sign.RISCVResidue
import Proofs.Secp256k1Sign.RISCVPointArgs

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations_append DataGrants dataGrants_append observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

open Crypto.Secp256k1.PublicKey (orderWords)

private theorem fetch_wide {s : CPU} (off : Addr) (h : Readable s.mem (s.reg 2 + off)) :
    DataGrants (fetchWords off 4) s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg,BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [fetchWords,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d]

private def regLess (dst lhs rhs : Reg) : Op := .core (.core (.sltu dst lhs rhs))
private def regMinus (dst lhs rhs : Reg) : Op := .core (.core (.core (.core (.sub dst lhs rhs))))

theorem reduction_grants {s : CPU} (h : Readable s.mem (s.reg 25)) :
    DataGrants reduction s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg] at a b c d
  have tail (dst r : Reg) (off : Addr) : subtractNext dst r off =
      [scalar (.load .double 30 25 off) 4,regLess 31 r 30,regMinus dst r 30,
       regLess 30 dst 29,regMinus dst dst 29,scalar (.or 29 31 30) 4] := rfl
  have front : subtractOrder =
      [scalar (.load .double 30 25 0) 4,regLess 29 14 30,regMinus 5 14 30] ++
      subtractNext 6 15 8 ++ subtractNext 7 16 16 ++ subtractNext 28 17 24 := rfl
  simp (config := {decide := true}) [reduction, front, tail, chooseReduced, selectLane,
    DataGrants, regLess, regMinus, scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, a,b,c,d]

theorem residue_grants {s : CPU} (rx : Readable s.mem (s.reg 2 + 712#64))
    (pool : Readable s.mem (s.reg 25)) : DataGrants residueHead s := by
  have a := fetch_effect s 712 4
  rw [residueHead,dataGrants_append,dataGrants_append]
  refine ⟨⟨fetch_wide _ rx,reduction_grants ?_⟩,⟨rfl,rfl,rfl,rfl,trivial⟩⟩
  rw [a.memory,a.table]
  exact pool

attribute [local irreducible] runOps observations

theorem residue_replay {s : CPU} {base : Addr} (pc : s.pc = base + 0x7f2#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (rx : Readable s.mem (s.reg 2 + 712#64))
    (pool : Readable s.mem (s.reg 25))
    {b : Bool} (h : ResidueInput s b) (w : StoreAccess s 776) :
    Replay (program base) s (observations residueCode s) (runOps residueCode s) := by
  have check := block_checked base (off := 0x7f2) (by decide +kernel) residue_bytes
  have front := fragment_replay check pc code exec (residue_grants rx pool)
  have head := residue_head h
  have checked := block_checked base (off := 0x898) (by decide +kernel) store_bytes.2.2.2.1
  have q : (runOps residueHead s).pc = base + 0x898#64 := by rw [head.pc,pc,BitVec.add_assoc];rfl
  have data : StoreAccess (runOps residueHead s) 776 := by
    unfold StoreAccess
    rw [head.stack,head.memory]
    exact w
  rw [residueCode,observations_append,run_append]
  exact front.append (fragment_replay checked q (front.keeps_code code) (front.keeps_exec (r := ()) exec)
    (store_grants _ _ _ data))

theorem residue_public {s t : CPU} {b c} (h : ResidueInput s b) (g : ResidueInput t c)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) (base : s.reg 25 = t.reg 25) :
    observations residueCode s = observations residueCode t := by
  have a := residue_head h
  have d := residue_head g
  have store := store_public 776 4 4 (s := runOps residueHead s) (t := runOps residueHead t)
    (by rw [a.pc,d.pc,pc]) (by rw [a.stack,d.stack,sp])
  rw [residueCode,observations_append _ _ s,observations_append _ _ t,store]
  apply congrArg (· ++ _)
  have fs := fetch_effect s 712 4
  have ft := fetch_effect t 712 4
  have eq := fetch_public 712 4 pc sp
  have red := reduction_public (s := runOps (fetchWords 712 4) s) (t := runOps (fetchWords 712 4) t)
    (by rw [fs.pc,ft.pc,pc])
    (by rw [fs.table,ft.table,base])
  have u := (reduction_effect _ (fetched_table fs h.table)).2
  have v := (reduction_effect _ (fetched_table ft g.table)).2
  have pair := (pick_public (s := runOps reduction (runOps (fetchWords 712 4) s))
    (t := runOps reduction (runOps (fetchWords 712 4) t)) (by rw [u.pc,v.pc,fs.pc,ft.pc,pc])).1
  rw [residueHead,observations_append _ _ s,observations_append _ _ t,run_append,run_append,pair,
    observations_append _ _ s,observations_append _ _ t,eq,red]

end Crypto.Secp256k1.Sign.RISCV64
