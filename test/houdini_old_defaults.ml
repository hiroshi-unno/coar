(* The Houdini pre-pass's validator fields at the values they had before the
   2026-10-05 change of defaults, for the tests that exercise one switch of
   the pre-pass against the configuration that surrounded it when they were
   written.  Each test states the switch it is about on top of this; the
   values here keep the rest of the pre-pass (the candidate families, the
   question routes, the raced copy, the memo) as it was, so that a test's
   counts of questions, memo hits and kept atoms still measure that switch
   alone.  [pin c] is [c] with those fields set back. *)
let pin (c : Validation.Validator.Config.t) =
  {
    c with
    Validation.Validator.Config.houdini =
      (let h = c.Validation.Validator.Config.houdini in
       {
         h with
         questions =
           {
             h.questions with
             seq_instantiation = false;
             seq_plain_first_ms = None;
             atom_questions_prove_only = false;
             seq_question_ms = None;
             fixed_point_verdict_only = false;
             memo = { h.questions.memo with questions = false };
             mode = HoudiniConfig.Plain_first;
             drop_by_model =
               HoudiniConfig.Switch.drop_by_model_of ~on:false
                 ~solver_ms:(HoudiniConfig.Switch.drop_by_model_solver_ms h)
                 ~quantified_aside:
                   (HoudiniConfig.Switch.drop_by_model_quantified_aside h)
                 ~batch_ms:(HoudiniConfig.Switch.drop_by_model_batch_ms h)
                 ~conjunction_ms:None
                 ~conjunction_plain_first_ms:
                   (HoudiniConfig.Switch.conjunction_plain_first_ms h);
           };
         candidates =
           {
             h.candidates with
             exists_memberships = 0;
             guarded_frame_equations = 0;
             empty_guarded_frames = 0;
             array_pair_memberships = false;
             rec_fun_apps = 24;
             last_element_equations = 0;
             quantified_facts_frame_only = false;
             drop_premise_atoms = false;
           };
         quotas = { h.quotas with membership = 0 };
         final_check =
           {
             h.final_check with
             by_pieces = false;
             goals_only = false;
             seq_axiom_first = false;
           };
         schedule =
           HoudiniConfig.Switch.schedule_of
             ~before_synthesis:(HoudiniConfig.Switch.before_synthesis h)
             ~in_parallel:false
             ~declared_atoms:(HoudiniConfig.Switch.declared_atoms h)
             ~after_ms:(HoudiniConfig.Switch.after_ms h)
             ~parallel_unbounded:false
             ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
       });
    Validation.Validator.Config.questions =
      (let c = c in
       let q = c.Validation.Validator.Config.questions in
       {
         q with
         clause_check =
           {
             q.clause_check with
             seq_axiom_fallback = Validation.Validator.Config.No_fallback;
           };
       });
  }
