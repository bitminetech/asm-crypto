import Proofs.KzgVerifyBlobKzgProof.RISCVPointLive
import Proofs.KzgVerifyBlobKzgProof.RISCVPointSite
import Proofs.KzgVerifyBlobKzgProof.RISCVPointResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Decoder (l : Layout) (v : Input) (base : Address) (a : CPU) : Prop where
  rights : Rights l v base a
  point : ∀ {s c}, Launched l v base a s c → c.point → PointSite (base + BitVec.ofInt 64 (delta c)) s

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_outside Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt CheckedRun)
variable {sc : BorrowScope} {ctx ctx' : Ambient sc} {tick : Nat} {m n : Machine}
  {x y : CPU} {es : List Event}

structure Placement (base : Addr) (sc : BorrowScope) (x : CPU) : Prop where
  site : PointSite base x
  inside : Included (scopeAt base x) sc

structure PointExit (l : Layout) (v : Input) (base : Addr) (a : CPU) (c : Phase)
    (ctx : Ambient sc) (tick : Nat) (m : Machine) (s x : CPU) (es : List Event)
    (n : Machine) (t y : CPU) : Prop where
  path : KzgValidateG1.RISCV64.Execution ctx.schedule tick m x es n y
  system : SystemRegistersAgree m n
  rights : Allowed sc (es.map Point.row)
  live : Live sc n t y
  retained : Retained s.mem t.mem
  plain : BlsXmd.RISCV64.Plain s t
  patch : t = keyAfter (scopeAt (base + BitVec.ofInt 64 (delta c)) x) s y
  progress : Resumed l v base a t c

theorem Launched.point_exit (p : Entry l v base a) (h : Launched l v base a s c)
    (which : c.point) (z : Live sc m s x) (i : Placement (base + BitVec.ofInt 64 (delta c)) sc x)
    (r : KzgValidateG1.RISCV64.Resources (base + BitVec.ofInt 64 (delta c)) x)
    (run : CheckedRun (base + BitVec.ofInt 64 (delta c)) x (nested ctx i.inside tick).schedule m es n y) :
    ∃ t, PointExit l v base a c ctx tick m s x es n t y := by
  have ret := Point.retained i.inside z.agree run.run
  have result := Point.result r z.agree i.inside run.value
  obtain ⟨path,live,rights⟩ := Point.resumed i.inside z run
  refine ⟨_,path,run.system,rights,live,ret,⟨result.gp,result.tp⟩,rfl,
    h.point_resume p which result ret ?_⟩
  intro u away
  apply key_outside
  change ¬((KzgValidateG1.RISCV64.fullStack x).Contains u ∨ (KzgValidateG1.RISCV64.output x).Contains u)
  rw [Point.stack z.agree,Point.dest z.agree]
  exact away

theorem Launched.point_pair (p : Decoder l v base a) (q : Decoder l v base b)
    (h : Launched l v base a s c) (g : Launched l v base b t c)
    (which : c.point) (same : Same a b)
    (z : Live sc m s x) (w : Live sc n t y)
    (i : Placement (base + BitVec.ofInt 64 (delta c)) sc x) (k : Placement (base + BitVec.ofInt 64 (delta c)) sc y)
    (left right : Ambient sc) (atTick : Nat) :
    ∃ e f j u d r o, List.length e ≤ KzgValidateG1.RISCV64.instructionBound ∧
      PointExit l v base a c left atTick m s x e f u d ∧
      PointExit l v base b c right atTick n t y e j r o := by
  have r := Point.resources (h.point_resources p.rights.entry which (p.point h which)) z.agree i.site
  have d := Point.resources (g.point_resources q.rights.entry which (q.point g which)) w.agree k.site
  have pub := Point.shared r d z.agree w.agree i.inside k.inside
    (h.point_public p.rights.entry q.rights.entry g which same)
  obtain ⟨e,f,j,x',y',limit,one,two⟩ := KzgValidateG1.RISCV64.retire_pair
    (envS := (nested left i.inside atTick).schedule) (envT := (nested right k.inside atTick).schedule)
    (z.agree.pc.symm.trans h.pc) (w.agree.pc.symm.trans g.pc) r d pub z.board w.board z.state w.state
  obtain ⟨u,exit⟩ := h.point_exit p.rights.entry which z i r one
  obtain ⟨v',done⟩ := g.point_exit q.rights.entry which w k d two
  exact ⟨e,f,j,u,x',v',y',limit,exit,done⟩

#print axioms Launched.point_exit
#print axioms Launched.point_pair

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
