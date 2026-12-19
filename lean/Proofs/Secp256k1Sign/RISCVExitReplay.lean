import Proofs.Secp256k1Sign.RISCVExitAccess
import Proofs.Secp256k1Sign.RISCVOutputAccess

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

structure OutputAccess (s : CPU) : Prop where
  ry : Readable s.mem (s.reg 2 + 160#64)
  pool : Readable s.mem (s.reg 25)
  half : Readable s.mem (halfAt s)
  src : ∀ i : Fin 32, (Access.read (s.reg 2 + 128#64 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true
  dst : ∀ i : Fin 64, (Access.write (s.reg 19 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true

attribute [local irreducible] runOps observations

theorem reverse_replay {base : Addr} {s : CPU} (h : OutputAccess s) (sep : Separate s)
    (pc : s.pc = base + 0x9e4#64) (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) (n : Nat) (hn : n ≤ 4) :
    Replay (program base) s (observations (rCode n) s) (runOps (rCode n) s) := by
  induction n with
  | zero =>
    have data : DataGrants rSetup s := ⟨rfl,rfl,rfl,trivial⟩
    exact fragment_replay (rSetup_checked base) pc code exec data
  | succ n ih =>
    have bound : n < 4 := by omega
    have path := ih (by omega)
    have prev := reverse_loop s sep n (by omega)
    have q : (runOps (rCode n) s).pc = base + 0x9ee#64 := by
      rw [prev.pc,if_pos bound,pc,BitVec.add_assoc]; rfl
    have data : DataGrants rLoop (runOps (rCode n) s) := by
      apply reverse_grants
      · intro i
        apply path.keeps_access
        have shift : sourceR s n + (-8#64) = sourceR s (n+1) := by
          interval_cases n <;> simp [sourceR,BitVec.add_assoc]
        rw [prev.src,shift,sourceR,BitVec.add_assoc,← BitVec.ofNat_add]
        exact h.src ⟨_,by have := i.isLt; omega⟩
      · intro i
        apply path.keeps_access
        rw [prev.dst,outputR,BitVec.add_assoc,← BitVec.ofNat_add]
        exact h.dst ⟨_,by have := i.isLt; omega⟩
    have step := fragment_replay (rLoop_checked base) q (path.keeps_code code)
      (path.keeps_exec (r := ()) exec) data
    rw [rCode,run_append,observations_append]
    exact path.append step

theorem tail_grants {s : CPU} (w : CanWrite s) (h : OutputAccess s) :
    DataGrants tailCode (first s) := by
  obtain ⟨a,b,c,d,_⟩ := phases s w
  have kept (p : Addr) (hs : Readable s.mem p) : Readable (first s).mem p :=
    fun i => still_permitted (rCode 4) s _ (hs i)
  have half : (loadedS s).pc + 0x1bba#64 = halfAt s := by
    rw [b.pc,a.pc]; simp [halfAt,BitVec.add_assoc]
  have read : Readable (first s).mem ((first s).reg 2 + 160#64) := by
    rw [a.sp]; exact kept _ h.ry
  have low : DataGrants normalize (loadedS s) := by
    apply low_grants
    · rw [half,b.memory]; exact kept _ h.half
    · rw [b.table,b.memory,a.pool]; exact kept _ h.pool
    · rw [b.stack,b.memory]; exact read
  have stores : DataGrants emit (reduced s) := by
    apply emit_grants
    intro i
    rw [c.output,b.output,a.out,c.memory,b.memory]
    exact still_permitted (rCode 4) s _ (h.dst ⟨32 + i.val,by have := i.isLt; omega⟩)
  simp only [tailCode,dataGrants_append,run_append]
  exact ⟨⟨⟨fetch_grants 160 read,low⟩,stores⟩,rfl,trivial⟩

theorem success_replay {base : Addr} {s : CPU} (w : CanWrite s) (h : OutputAccess s)
    (pc : s.pc = base + 0x9e4#64) (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations success s) (runOps success s) := by
  have path := reverse_replay h w.reverse pc code exec 4 (by decide)
  have q : (first s).pc = base + 0xa36#64 := by
    rw [(phases s w).a.pc,pc]; simp [BitVec.add_assoc]
  have step := fragment_replay (tailCode_checked base) q (path.keeps_code code)
    (path.keeps_exec (r := ()) exec) (tail_grants w h)
  have shape : success = rCode 4 ++ tailCode := by simp only [success,tailCode,List.append_assoc]
  rw [shape,run_append,observations_append]
  exact path.append step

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
    by_cases lt : a.x.toNat < order
    · have q : (recovered s).pc = base + 0x9e4#64 := by rw [v.pc,if_pos lt,pc,BitVec.add_assoc]; rfl
      have rights : OutputAccess (recovered s) := by
        constructor
        · rw [v.memory,v.sp]; exact access.ry
        · rw [v.memory,v.pool]; exact access.pool
        · rw [v.memory,halfAt,v.pc,if_pos lt,BitVec.add_assoc]; exact access.half
        · rw [v.memory,v.sp]; exact access.src
        · rw [v.memory,v.out]; exact access.dst
      have last := success_replay (v.writes lt) rights q (both.keeps_code code) (both.keeps_exec (r := ()) exec)
      simp only [if_pos lt,observations_append,run_append]
      exact both.append last
    · rw [if_neg lt,observations_append,run_append]
      exact both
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

end Crypto.Secp256k1.Sign.RISCV64
