import Proofs.BlsMillerDouble.ARMOriginal
import Proofs.BlsMillerDouble.ARMReturn
import Proofs.BlsMillerDouble.ARMWalk
import Proofs.BlsG2Add.ARMResources

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted checkStraightLine)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta)
open Crypto.BlsMiller (saves owned word_reads word_writes)
open Crypto.BlsMiller.ARM64 (Trace Path Context replay_main Returned)
open Crypto.BlsG2Add.ARM64 (aligned_sub)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Arm64 (State)

abbrev platform : Nat → Bool := fun i => i == 18

structure Entry (base : Word) (s : State) : Prop where
  ctx : Context false base (locations s) 864 s
  aligned : s.spAligned = true
  live : s.status = .Running
  pc : s.pc = base

abbrev captured (s : State) := runDecoded capture s

structure Start (base : Word) (s : State) (es : Trace) : Prop where
  path : Path false base s es (captured s)
  record : Replay (program base) s capture es (captured s)
  cap : Captured s (captured s)
  ready : Ready base (locations s) 864 (captured s) 48

variable {base : Word} {s t u : State} {es fs : Trace}

theorem Entry.start (a : Entry base s) : ∃ es, Start base s es := by
  have e := a.ctx.bounds.space.toExtents
  have valid := (partition s).valid e
  have inside := (partition s).inside e
  rw [saves_exact] at valid inside
  have writable := word_writes (n := 12) valid
    (fun p h => a.ctx.memory.writes p (.inr (.inr (inside p h)))) (by change 96 ≤ 96; decide)
  have aligned := aligned_sub _ 96#64 (beq_iff_eq.mp a.aligned) (by decide)
  have cap : Captured s (captured s) := capture_effect s a.aligned aligned writable
  have live := cap.live.trans a.live
  obtain ⟨es,r⟩ := fragment_replay (bytes := Image.arm64Instructions) capture_code
    (by simpa using a.pc : s.pc = base + BitVec.ofNat 64 0) (a.ctx.code .main) live
  have path := replay_main (k := false) (base := base) r (checkStraightLine_permitted capture_code)
  have frame (p : Word) (no : ¬owned (locations s) 864 p) :
      (captured s).mem.cells p = s.mem.cells p := by
    have outside := caller_outside_delta _ valid p (fun hit => no (.inr (.inr (inside p hit))))
    rw [cap.memory]
    apply Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _
    exact Nat.le_trans (by decide : 8 * 12 ≤ 96) outside
  exact ⟨es,path,r,cap,a.ctx.advance path frame,cap.pointers,cap.pc.trans (by rw [a.pc]),live⟩

theorem capture_frame (s : State) : RegisterFrame platform s (captured s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem release_frame (s : State) : RegisterFrame platform s (runDecoded release s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

structure Exit (base : Word) (s u : State) : Prop where
  ctx : Context false base (locations s) 864 u
  live : u.status = .Running
  pc : u.pc = base + 644#64
  stack : u.sp = (locations s).work
  saved : ∀ p, (saves (locations s) 864 96).Contains p →
    u.mem.cells p = (captured s).mem.cells p

theorem Exit.readable (a : Exit base s u) (i : Fin 12) :
    u.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have e := a.ctx.bounds.space.toExtents
  have valid := (partition s).valid e
  have inside := (partition s).inside e
  rw [saves_exact] at valid inside
  exact word_reads valid (fun p h => a.ctx.memory.reads p (.inr (.inr (inside p h)))) (by change 96 ≤ 96; decide) i

structure Epilogue (base : Word) (s u : State) (es : Trace) : Prop where
  path : Path false base u es (runDecoded release u)
  record : Replay (program base) u release es (runDecoded release u)
  effect : Returned s u (runDecoded release u)
  exit : Exit base s u

theorem Exit.finish (a : Exit base s u) (h : Entry base s) (cap : Captured s (captured s)) :
    ∃ es, Epilogue base s u es := by
  have aligned := aligned_sub _ 96#64 (beq_iff_eq.mp h.aligned) (by decide)
  have done := return_effect s u a.live a.stack (beq_iff_eq.mpr aligned) a.readable
    (saved_words (u := u) a.ctx.bounds.space.toExtents cap a.saved)
  have check : checkStraightLine program 644 release = true := exact_fragments.2.2.2
  obtain ⟨es,r⟩ := fragment_replay (bytes := Image.arm64Instructions) check
    (base := base) (s := u) a.pc (a.ctx.code .main) done.live
  exact ⟨es,replay_main (k := false) (base := base) r (checkStraightLine_permitted check),r,done,a⟩

#print axioms Entry.start
#print axioms capture_frame
#print axioms release_frame
#print axioms Exit.readable
#print axioms Exit.finish

end Crypto.BlsMillerDouble.ARM64
