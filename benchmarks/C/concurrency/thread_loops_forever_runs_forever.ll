; ModuleID = 'thread_loops_forever_runs_forever.c'
source_filename = "thread_loops_forever_runs_forever.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @spin(ptr noundef %0) #0 !dbg !11 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !16, !DIExpression(), !17)
  br label %3, !dbg !18

3:                                                ; preds = %1, %3
  br label %3, !dbg !18, !llvm.loop !19
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !21 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !25, !DIExpression(), !29)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @spin, ptr noundef null) #3, !dbg !30
  %4 = load i32, ptr %2, align 4, !dbg !31
  %5 = call i32 @pthread_join(i32 noundef %4, ptr noundef null), !dbg !32
  ret i32 0, !dbg !33
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8, !9}
!llvm.ident = !{!10}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "thread_loops_forever_runs_forever.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "061aba2a7ce2c10076a5cf1ca6bda73b")
!2 = !{i32 1, !"NumRegisterParameters", i32 0}
!3 = !{i32 7, !"Dwarf Version", i32 5}
!4 = !{i32 2, !"Debug Info Version", i32 3}
!5 = !{i32 1, !"wchar_size", i32 4}
!6 = !{i32 8, !"PIC Level", i32 2}
!7 = !{i32 7, !"PIE Level", i32 2}
!8 = !{i32 7, !"uwtable", i32 2}
!9 = !{i32 7, !"frame-pointer", i32 2}
!10 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!11 = distinct !DISubprogram(name: "spin", scope: !1, file: !1, line: 5, type: !12, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !15)
!12 = !DISubroutineType(types: !13)
!13 = !{!14, !14}
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!15 = !{}
!16 = !DILocalVariable(name: "a", arg: 1, scope: !11, file: !1, line: 5, type: !14)
!17 = !DILocation(line: 5, column: 18, scope: !11)
!18 = !DILocation(line: 6, column: 3, scope: !11)
!19 = distinct !{!19, !18, !20}
!20 = !DILocation(line: 7, column: 3, scope: !11)
!21 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 10, type: !22, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !15)
!22 = !DISubroutineType(types: !23)
!23 = !{!24}
!24 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!25 = !DILocalVariable(name: "t", scope: !21, file: !1, line: 11, type: !26)
!26 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !27, line: 27, baseType: !28)
!27 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!28 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!29 = !DILocation(line: 11, column: 13, scope: !21)
!30 = !DILocation(line: 12, column: 3, scope: !21)
!31 = !DILocation(line: 13, column: 16, scope: !21)
!32 = !DILocation(line: 13, column: 3, scope: !21)
!33 = !DILocation(line: 14, column: 3, scope: !21)
