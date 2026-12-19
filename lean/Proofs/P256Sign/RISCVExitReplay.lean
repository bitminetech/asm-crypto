import Proofs.P256Sign.RISCVExitAccess
import Proofs.P256Sign.RISCVOutputAccess

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

structure OutputAccess (s : CPU) : Prop where
  ry : Readable s.mem (s.reg 2 + 160#64)
  dst : ∀ i : Fin 64, (Access.write (s.reg 19 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true

attribute [local irreducible] runOps observations

private theorem part_grants (s : CPU)
    (dst : ∀ i : Fin 32, (Access.write (s.reg 19 + BitVec.ofNat 64 (32 + i.val)) .byte).permitted s.mem = true) :
    DataGrants emitPart s := by
  rw [emitPart,dataGrants_append]
  exact ⟨emit_grants s dst,rfl,trivial⟩

theorem success_replay {base : Addr} {s : CPU} (h : OutputAccess s)
    (pc : s.pc = base + 0xa20#64) (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations success s) (runOps success s) := by
  have u := phases s
  have a := fragment_replay (startOutput_checked base) pc code exec
    (show DataGrants startOutput s from ⟨rfl,rfl,trivial⟩)
  have r : DataGrants emitPart (beforeR s) := by
    apply part_grants
    intro i
    rw [u.r.dst,u.r.mem,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
    exact h.dst ⟨i.val,by omega⟩
  have b := fragment_replay (emitPart_checked base)
    (show (beforeR s).pc = base + 0xa24#64 by rw [u.r.pc,pc,BitVec.add_assoc]; rfl)
    (a.keeps_code code) (a.keeps_exec (r := ()) exec) r
  have ab := a.append b
  have read : Readable (afterR s).mem ((afterR s).reg 2 + 160#64) := by
    rw [u.first.sp,u.r.sp]
    exact fun i => ab.keeps_access _ (h.ry i)
  have mid : DataGrants prepareS (afterR s) := by
    rw [prepareS,dataGrants_append,dataGrants_append]
    refine ⟨⟨⟨rfl,trivial⟩,fetch_grants 160 ?_⟩,rfl,trivial⟩
    have reset (v : CPU) :
        (runOps resetOutput v).reg 2 = v.reg 2 ∧ (runOps resetOutput v).mem = v.mem := by
      simp (config := {decide := true}) [resetOutput,runOps,Crypto.X25519.Invert.RISCV64.scalar,
        Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
        CPU.advance,CPU.put,CPU.reg]
    rw [(reset _).1,(reset _).2]
    exact read
  have c := fragment_replay (prepareS_checked base)
    (show (afterR s).pc = base + 0xb28#64 by rw [u.firstPC,pc,BitVec.add_assoc]; rfl)
    (ab.keeps_code code) (ab.keeps_exec (r := ()) exec) mid
  have abc := ab.append c
  have w : DataGrants emitPart (beforeS s) := by
    apply part_grants
    intro i
    rw [u.next.dst,u.first.limit,u.r.limit]
    exact abc.keeps_access _ (h.dst ⟨32 + i.val,by omega⟩)
  have d := fragment_replay (emitPart_checked base)
    (show (beforeS s).pc = base + 0xa24#64 by rw [u.nextPC,pc,BitVec.add_assoc]; rfl)
    (abc.keeps_code code) (abc.keeps_exec (r := ()) exec) w
  have abcd := abc.append d
  have last := fragment_replay (okCode_checked base)
    (show (afterS s).pc = base + 0xb34#64 by rw [u.lastPC,pc,BitVec.add_assoc]; rfl)
    (abcd.keeps_code code) (abcd.keeps_exec (r := ()) exec)
    (show DataGrants okCode (afterS s) from ⟨rfl,trivial⟩)
  simp only [success,observations_append,run_append]
  exact abcd.append last

theorem dispatch_replay {base s a} (h : AtExit a s) (pc : s.pc = base + 0x98c#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (access : ExitAccess s) :
    Replay (program base) s (observations (dispatch a) s) (runOps (dispatch a) s) := by
  have front := fragment_replay (exhaustion_checked base) pc code exec (exhaustion_data s)
  unfold dispatch
  by_cases full : a.full = true
  · rw [if_pos full]
    have u := check_exit h full
    have v := recover_exit h full
    have p : (checked s).pc = base + 0x992#64 := by rw [u.pc,pc,BitVec.add_assoc]; rfl
    have read : DataGrants recovery (checked s) := by
      apply recovery_grants
      · rw [u.memory,u.sp]; exact access.rx
      · rw [u.memory,u.pool]; exact access.pool
    have mid := fragment_replay (recovery_checked base) p (front.keeps_code code)
      (front.keeps_exec (r := ()) exec) read
    have both := front.append mid
    have q : (recovered s).pc = base + 0xa20#64 := by rw [v.pc,pc,BitVec.add_assoc]; rfl
    have rights : OutputAccess (recovered s) := by
      constructor
      · rw [v.memory,v.sp]; exact access.ry
      · rw [v.memory,v.out]; exact access.dst
    have last := success_replay rights q (both.keeps_code code) (both.keeps_exec (r := ()) exec)
    simp only [observations_append,run_append]
    exact both.append last
  · rw [if_neg full]; exact front

theorem linked_exit_pair {base s t a b} (hs : AtExit a s) (ht : AtExit b t)
    (ps : s.pc = base + 0x98c#64) (pt : t.pc = base + 0x98c#64)
    (ls : Loaded (program base) s.mem) (lt : Loaded (program base) t.mem)
    (es : CodeGrants SignImage.RISCV64.instructions base s)
    (et : CodeGrants SignImage.RISCV64.instructions base t) (vs : ExitAccess s) (vt : ExitAccess t)
    (sp : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) (out : s.reg 19 = t.reg 19)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, Replay (program base) s events (runOps (dispatch a) s) ∧
      Replay (program base) t events (runOps (dispatch b) t) ∧
      Done a s (runOps (dispatch a) s) ∧ Done b t (runOps (dispatch b) t) := by
  have x := dispatch_replay hs ps ls es vs
  have y := dispatch_replay ht pt lt et vt
  rw [(dispatch_public hs ht (ps.trans pt.symm) sp pool out same).2] at x
  exact ⟨_,x,y,dispatch_effect hs,dispatch_effect ht⟩

end Crypto.P256.Sign.RISCV64
