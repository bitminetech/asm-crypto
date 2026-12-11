import Proofs.SHA512Update.ARM64Result

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents save_code_events)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (update_frame linkLocal)

structure PublicEntry (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  context : s.readReg64 .x0 = t.readReg64 .x0
  descriptor : s.readReg64 .x1 = t.readReg64 .x1
  source : messageStart s = messageStart t
  length : messageCount s = messageCount t
  filled : fill s = fill t
  link : s.readReg64 .x30 = t.readReg64 .x30

set_option maxRecDepth 8192 in
theorem prefix_matched {base s t} (a : Opening base s) (b : Opening base t)
    (pub : PublicEntry s t) :
    ∃ events, LinkedReplay s events (described s) ∧ LinkedReplay t events (described t) ∧
      events.length = 16 := by
  have x := opened_replays a
  have y := opened_replays b
  have atStart (u : Arm64.State) (h : u.pc = base) : u.pc = base + BitVec.ofNat 64 0 := by simpa using h
  obtain ⟨_, xs⟩ := fragment_replay update_frame.1 (atStart s a.pc) a.text x.live
  obtain ⟨_, ys⟩ := fragment_replay update_frame.1 (atStart t b.pc) b.text y.live
  have saved := xs.decoded_events.trans ((save_code_events s 112#64 a.aligned a.bottomAligned a.saveWords).trans
    ((congrArg₂ (fun pc sp => frameEnterEvents pc sp 112#64) (a.pc.trans b.pc.symm) pub.stack).trans
      ((save_code_events t 112#64 b.aligned b.bottomAligned b.saveWords).symm.trans ys.decoded_events.symm)))
  have forms := linkLocal (checkStraightLine_permitted update_frame.1)
  obtain ⟨_, fs, ft⟩ := front_matched x.grants y.grants x.pc y.pc x.live y.live x.text y.text
    (x.stack.trans ((congrArg (· - 112#64) pub.stack).trans y.stack.symm))
    (x.context.trans (pub.context.trans y.context.symm))
    (x.descriptor.trans (pub.descriptor.trans y.descriptor.symm))
    ((opened_fill a).trans (pub.filled.trans (opened_fill b).symm))
  have frontForms := linkLocal (checkStraightLine_permitted front_checked)
  refine ⟨_, (LinkedReplay.from xs forms).append (LinkedReplay.from fs frontForms),
    (saved.symm ▸ LinkedReplay.from ys forms).append (LinkedReplay.from ft frontForms), ?_⟩
  simp only [List.length_append, xs.event_count, fs.event_count]
  decide +kernel

end Crypto.SHA512Update.ARM64
