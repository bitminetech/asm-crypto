import Proofs.BlsSkToPk.RISCVReady

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSecretKey.RISCV64 (modulusAddress validModulus Path validKey)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def launched (s : CPU) := launch s.pc s
def parsedState (s : CPU) := secretOut (launched s)

structure Decided (s u : CPU) : Prop where
  pc : u.pc = s.pc + 40#64
  result : u.reg 10#5 = status (key s)
  stack : u.reg 2#5 = (layoutAt s).low
  output : u.reg 18#5 = s.reg 11#5
  memory : Parsed (key s) (layoutAt s) (launched s).mem u.mem

structure ParseRun (s : CPU) (e : List (List Access)) : Prop where
  run : Replay (imagesAt s) s e (parsedState s)
  value : Decided s (parsedState s)
  decision : accepted (key s) = true ↔ validKey (launched s)
  literal : validModulus (launched s)
  parts : ∃ a b c, Path (secretBase s.pc) (launched s) (accepted (key s)) a b c ∧
    e = launchTrace s ++ (a ++ b ++ c)

theorem parse_path {s : CPU} (r : ParserResources s)
    (rights : CodeGrants riscvInstructions s.pc s)
    (write : ∀ j : Fin 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val))
      .double).permitted s.mem = true) :
    ∃ e, ParseRun s e := by
  let t := launched s
  have first : Replay (imagesAt s) s (launchTrace s) t := launch_path s r.code rights write
  have h : Launched s.pc s t := launch_effect s.pc s rfl
  have k := h.key_eq r.space r.valid r.inputAway
  have linked := h.literal r
  obtain ⟨exec,g,read⟩ := h.grants r first
  have aligned : (modulusAddress t).toNat % 8 = 0 := by rw [h.ptr]; exact r.tableAligned
  have valid : accepted (key s) = true ↔ validKey t := by rw [← k]; exact accepted_iff _
  have loaded := first.keeps_code r.code
  obtain ⟨a,b,c,path⟩ := BlsSecretKey.RISCV64.replay (base := secretBase s.pc) t h.pc
    (loaded.bytes .secret) g read aligned linked (accepted (key s)) valid
  have run := embed_secret h.pc loaded exec linked valid path
  have replay : Replay (imagesAt s) t (a ++ b ++ c) (secretOut t) := by
    unfold secretOut
    rw [k]
    exact run
  obtain ⟨pos,result,sp,output,m⟩ := secret_effect t linked
  rw [h.scalar] at m
  have v : (layoutAt s).scalar.Valid := r.space.extent 2048 32 (by change 2048+32 ≤ 2480; decide)
  have ret : (Child.secret.link s.pc).toNat % 2 = 0 := by
    change (s.pc + 40#64).toNat % 2 = 0
    have even := rights.align
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,even]
    decide
  rw [h.link] at pos
  exact ⟨_,first.append replay,⟨pos.trans (aligned_link _ ret),result.trans (congrArg status k),
    sp.trans h.stack,output.trans h.output,parse_spec v k m⟩,valid,linked,a,b,c,path,rfl⟩

theorem parse_public {s t : CPU} {e f} (p : ParseRun s e) (q : ParseRun t f)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (ok : accepted (key s) = accepted (key t)) : e = f := by
  obtain ⟨a,b,c,h,rfl⟩ := p.parts
  obtain ⟨d,j,k,g,rfl⟩ := q.parts
  have l : Launched s.pc s (launched s) := launch_effect s.pc s rfl
  have r : Launched t.pc t (launched t) := launch_effect t.pc t rfl
  have stack : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  have test := p.decision
  rw [ok] at test
  have same : BlsSecretKey.RISCV64.SamePublic (launched s) (launched t) :=
    ⟨by rw [l.pc,r.pc,pc],by rw [l.stack,r.stack,stack],by rw [l.link,r.link,pc],
     by rw [l.input,r.input,input],by rw [l.scalar,r.scalar,stack],test.symm.trans q.decision⟩
  rw [pc,ok] at h
  rw [launch_public pc sp,BlsSecretKey.RISCV64.public_trace same _ p.literal q.literal test q.decision h g]

end Crypto.BlsSkToPk.RISCV64
