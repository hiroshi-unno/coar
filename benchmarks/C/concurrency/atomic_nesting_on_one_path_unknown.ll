; ModuleID = 'atomic_nesting_on_one_path_unknown.c'
source_filename = "atomic_nesting_on_one_path_unknown.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @a(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  %3 = alloca i32, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
    #dbg_declare(ptr %3, !22, !DIExpression(), !23)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !24
  store i32 %4, ptr %3, align 4, !dbg !23
  %5 = load i32, ptr %3, align 4, !dbg !25
  %6 = icmp ne i32 %5, 0, !dbg !25
  br i1 %6, label %7, label %8, !dbg !27

7:                                                ; preds = %1
  call void @__VERIFIER_atomic_begin(), !dbg !28
  br label %8, !dbg !28

8:                                                ; preds = %7, %1
  call void @__VERIFIER_atomic_begin(), !dbg !29
  store i32 1, ptr @x, align 4, !dbg !30
  call void @__VERIFIER_atomic_end(), !dbg !31
  store i32 0, ptr @x, align 4, !dbg !32
  %9 = load i32, ptr %3, align 4, !dbg !33
  %10 = icmp ne i32 %9, 0, !dbg !33
  br i1 %10, label %11, label %12, !dbg !35

11:                                               ; preds = %8
  call void @__VERIFIER_atomic_end(), !dbg !36
  br label %12, !dbg !36

12:                                               ; preds = %11, %8
  ret ptr null, !dbg !37
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @__VERIFIER_atomic_begin() #1

declare void @__VERIFIER_atomic_end() #1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @b(ptr noundef %0) #0 !dbg !38 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !39, !DIExpression(), !40)
  %3 = load i32, ptr @x, align 4, !dbg !41
  %4 = icmp eq i32 %3, 1, !dbg !43
  br i1 %4, label %5, label %6, !dbg !44

5:                                                ; preds = %1
  call void @reach_error(), !dbg !45
  br label %6, !dbg !45

6:                                                ; preds = %5, %1
  ret ptr null, !dbg !46
}

declare void @reach_error() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !47 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !50, !DIExpression(), !54)
    #dbg_declare(ptr %3, !55, !DIExpression(), !56)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @a, ptr noundef null) #3, !dbg !57
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @b, ptr noundef null) #3, !dbg !58
  %6 = load i32, ptr %2, align 4, !dbg !59
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !60
  %8 = load i32, ptr %3, align 4, !dbg !61
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !62
  ret i32 0, !dbg !63
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 9, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "atomic_nesting_on_one_path_unknown.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "9615b4225b2b2dd44acee780a25a84c1")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "a", scope: !3, file: !3, line: 10, type: !16, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "p", arg: 1, scope: !15, file: !3, line: 10, type: !18)
!21 = !DILocation(line: 10, column: 15, scope: !15)
!22 = !DILocalVariable(name: "c", scope: !15, file: !3, line: 11, type: !5)
!23 = !DILocation(line: 11, column: 7, scope: !15)
!24 = !DILocation(line: 11, column: 11, scope: !15)
!25 = !DILocation(line: 12, column: 7, scope: !26)
!26 = distinct !DILexicalBlock(scope: !15, file: !3, line: 12, column: 7)
!27 = !DILocation(line: 12, column: 7, scope: !15)
!28 = !DILocation(line: 12, column: 10, scope: !26)
!29 = !DILocation(line: 13, column: 3, scope: !15)
!30 = !DILocation(line: 14, column: 5, scope: !15)
!31 = !DILocation(line: 15, column: 3, scope: !15)
!32 = !DILocation(line: 16, column: 5, scope: !15)
!33 = !DILocation(line: 17, column: 7, scope: !34)
!34 = distinct !DILexicalBlock(scope: !15, file: !3, line: 17, column: 7)
!35 = !DILocation(line: 17, column: 7, scope: !15)
!36 = !DILocation(line: 17, column: 10, scope: !34)
!37 = !DILocation(line: 18, column: 3, scope: !15)
!38 = distinct !DISubprogram(name: "b", scope: !3, file: !3, line: 20, type: !16, scopeLine: 20, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!39 = !DILocalVariable(name: "p", arg: 1, scope: !38, file: !3, line: 20, type: !18)
!40 = !DILocation(line: 20, column: 15, scope: !38)
!41 = !DILocation(line: 20, column: 24, scope: !42)
!42 = distinct !DILexicalBlock(scope: !38, file: !3, line: 20, column: 24)
!43 = !DILocation(line: 20, column: 26, scope: !42)
!44 = !DILocation(line: 20, column: 24, scope: !38)
!45 = !DILocation(line: 20, column: 32, scope: !42)
!46 = !DILocation(line: 20, column: 47, scope: !38)
!47 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 21, type: !48, scopeLine: 21, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!48 = !DISubroutineType(types: !49)
!49 = !{!5}
!50 = !DILocalVariable(name: "t1", scope: !47, file: !3, line: 22, type: !51)
!51 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !52, line: 27, baseType: !53)
!52 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!53 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!54 = !DILocation(line: 22, column: 13, scope: !47)
!55 = !DILocalVariable(name: "t2", scope: !47, file: !3, line: 22, type: !51)
!56 = !DILocation(line: 22, column: 17, scope: !47)
!57 = !DILocation(line: 23, column: 3, scope: !47)
!58 = !DILocation(line: 24, column: 3, scope: !47)
!59 = !DILocation(line: 25, column: 16, scope: !47)
!60 = !DILocation(line: 25, column: 3, scope: !47)
!61 = !DILocation(line: 26, column: 16, scope: !47)
!62 = !DILocation(line: 26, column: 3, scope: !47)
!63 = !DILocation(line: 27, column: 3, scope: !47)
